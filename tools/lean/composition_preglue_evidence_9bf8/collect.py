#!/usr/bin/env python3
"""Read one pinned standard Lean run and publish a small transport-only packet."""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import time
import urllib.error
import urllib.request

import extract_hosted_evidence as extract

API = "https://api.github.com/"
OPERATIONAL_BRANCH = "codex/composition-evidence-9bf8"
WORKFLOW = ".github/workflows/composition-preglue-evidence-9bf8.yml"
HERE = Path(__file__).resolve().parent
REPO_ROOT = HERE.parents[2]
CHUNK = 1024 * 1024


def digest(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, response, code, message, headers, new_url):
        return None


class GitHub:
    def __init__(self):
        self.token = os.environ["GITHUB_TOKEN"]
        self.opener = urllib.request.build_opener(NoRedirect())

    def request(self, relative):
        extract.require(not relative.startswith("/") and "://" not in relative,
                        "GitHub API path must remain relative")
        return urllib.request.Request(API + relative, headers={
            "Authorization": "Bearer " + self.token,
            "Accept": "application/vnd.github+json",
            "X-GitHub-Api-Version": "2022-11-28",
            "Accept-Encoding": "identity"})

    def json(self, relative):
        with self.opener.open(self.request(relative), timeout=45) as response:
            data = response.read(32 * CHUNK + 1)
        extract.require(len(data) <= 32 * CHUNK, "Oversized GitHub JSON response")
        return json.loads(data)

    def signed_location(self, relative):
        # The authenticated request must not follow the redirect. In particular,
        # its Authorization header must never be copied to the storage host.
        try:
            response = self.opener.open(self.request(relative), timeout=45)
        except urllib.error.HTTPError as error:
            extract.require(error.code in (301, 302, 303, 307, 308),
                            "GitHub did not return the expected storage redirect")
            location = error.headers.get("Location", "")
            error.close()
        else:
            response.close()
            raise ValueError("Expected an explicit GitHub storage redirect")
        extract.require(location.startswith("https://"), "Storage redirect must use HTTPS")
        return location


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("x", encoding="utf-8") as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")


def download_public_url(url, destination, maximum):
    # This request carries no GitHub token or authentication headers.
    request = urllib.request.Request(url, headers={"Accept-Encoding": "identity"})
    received = 0
    with urllib.request.urlopen(request, timeout=45) as response, destination.open("xb") as target:
        while data := response.read(CHUNK):
            received += len(data)
            extract.require(received <= maximum, "Job log exceeds the explicit transfer budget")
            target.write(data)


def verify_self(configuration, configuration_path):
    extract.require(os.environ.get("GITHUB_ACTIONS") == "true" and
                    os.environ.get("GITHUB_REPOSITORY") == extract.REPO and
                    os.environ.get("GITHUB_EVENT_NAME") == "push" and
                    os.environ.get("GITHUB_REF") == "refs/heads/" + OPERATIONAL_BRANCH,
                    "Evidence collector is on the wrong repository/event/branch")
    commit = subprocess.check_output(
        ["git", "rev-parse", "HEAD"], cwd=REPO_ROOT, text=True).strip()
    extract.require(commit == os.environ["GITHUB_SHA"] ==
                    os.environ["GITHUB_WORKFLOW_SHA"], "Evidence workflow checkout differs")
    controls = {**configuration["pinned_files"], **configuration["standard_controls"]}
    for relative, expected in controls.items():
        path = REPO_ROOT / relative
        extract.require(path.is_file() and not path.is_symlink() and digest(path) == expected,
                        "Reviewed operational or standard control changed: " + relative)
        committed = subprocess.check_output(
            ["git", "show", commit + ":" + relative], cwd=REPO_ROOT)
        extract.require(hashlib.sha256(committed).hexdigest() == expected,
                        "Operational checkout has uncommitted control bytes")
    relative_config = configuration_path.relative_to(REPO_ROOT).as_posix()
    committed_config = subprocess.check_output(
        ["git", "show", commit + ":" + relative_config], cwd=REPO_ROOT)
    extract.require(committed_config == configuration_path.read_bytes(),
                    "Target configuration differs from its committed bytes")
    return commit


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", type=Path, required=True)
    parser.add_argument("--state", type=Path, required=True)
    args = parser.parse_args()
    configuration_path = args.config.resolve()
    configuration = json.loads(configuration_path.read_text())
    own_commit = verify_self(configuration, configuration_path)
    target = configuration["target"]
    extract.require(target["repository"] == extract.REPO and
                    target["workflow_path"] == ".github/workflows/lean-ci.yml" and
                    target["head_branch"] == extract.BRANCH and target["attempt"] == 2 and
                    isinstance(target["job_id"], int) and
                    isinstance(target["run_id"], int) and
                    re.fullmatch(r"[0-9a-f]{40}", target["head_sha"]),
                    "Unexpected original standard-run scope")
    state = args.state.resolve()
    extract.require(not state.exists(), "Use a fresh collector state directory")
    state.mkdir()
    inputs, output, private = state / "inputs", state / "selected", state / "private"
    inputs.mkdir()
    private.mkdir(mode=0o700)
    github = GitHub()
    prefix = "repos/" + extract.REPO
    run_path = prefix + "/actions/runs/" + str(target["run_id"])
    deadline = time.monotonic() + 300 * 60
    while True:
        run = github.json(run_path)
        extract.require(run["id"] == target["run_id"] and
                        run["run_attempt"] == target["attempt"] and
                        run["repository"]["full_name"] == extract.REPO and
                        run["head_repository"]["full_name"] == extract.REPO and
                        run["head_branch"] == target["head_branch"] and
                        run["head_sha"] == target["head_sha"] and
                        run["path"] == target["workflow_path"] and run["event"] == "pull_request",
                        "Original standard run was replaced or differs from pinned scope")
        if run["status"] == "completed":
            break
        extract.require(time.monotonic() < deadline, "Pinned standard run did not finish in time")
        print(json.dumps({"waiting_for_standard_run": target["run_id"], "status": run["status"]}),
              flush=True)
        time.sleep(30)
    write_json(inputs / "run.json", run)
    jobs = github.json(run_path + f"/attempts/{target['attempt']}/jobs?per_page=100")
    extract.require(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1,
                    "Expected the single original standard Lean job")
    job = jobs["jobs"][0]
    extract.require(job["id"] == target["job_id"] and job["name"] == "lean" and
                    job["run_id"] == target["run_id"] and
                    job["status"] == "completed", "Unexpected original Lean job")
    write_json(inputs / "job.json", job)
    download_public_url(github.signed_location(
        prefix + "/actions/jobs/" + str(job["id"]) + "/logs"),
        inputs / "job.log", 512 * CHUNK)
    integration, _, _ = extract.log_facts((inputs / "job.log").read_text())
    commit = github.json(prefix + "/commits/" + integration)
    extract.require(commit["sha"] == integration and len(commit["parents"]) == 2 and
                    commit["parents"][1]["sha"] == target["head_sha"],
                    "Original checkout is not the pinned PR integration")
    write_json(inputs / "commit.json", commit)
    # Verify the original executed controls directly at the authenticated merge.
    for relative, expected in configuration["standard_controls"].items():
        value = github.json(prefix + "/contents/" + relative + "?ref=" + integration)
        extract.require(value["encoding"] == "base64", "Unsupported control-file encoding")
        data = base64.b64decode(value["content"], validate=False)
        extract.require(hashlib.sha256(data).hexdigest() == expected,
                        "Original standard controller differs from reviewed bytes")
        destination = inputs / "original-controls" / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        with destination.open("xb") as stream:
            stream.write(data)
    artifact_list = github.json(run_path + "/artifacts?per_page=100")
    artifacts = [a for a in artifact_list["artifacts"]
                 if a["name"] == f"lean-checkpoint-{target['attempt']}"]
    extract.require(artifact_list["total_count"] == len(artifact_list["artifacts"]) and
                    len(artifacts) == 1, "Ambiguous or paginated original checkpoint")
    artifact = artifacts[0]
    extract.require(artifact["workflow_run"]["id"] == target["run_id"] and
                    artifact["workflow_run"]["head_sha"] == target["head_sha"] and
                    not artifact["expired"], "Original artifact producer differs")
    write_json(inputs / "artifact.json", artifact)
    url_file = private / "checkpoint-url"
    location = github.signed_location(prefix + "/actions/artifacts/" + str(artifact["id"]) + "/zip")
    with url_file.open("x", encoding="utf-8") as stream:
        stream.write(location + "\n")
    url_file.chmod(0o600)
    location = None
    original_argv = sys.argv
    try:
        sys.argv = ["extract_hosted_evidence.py", "--url-file", str(url_file),
                    "--job-log", str(inputs / "job.log"), "--run-json", str(inputs / "run.json"),
                    "--artifact-json", str(inputs / "artifact.json"),
                    "--commit-json", str(inputs / "commit.json"),
                    "--expected-head", target["head_sha"],
                    "--expected-attempt", str(target["attempt"]), "--output", str(output),
                    "--max-save-mib", "96", "--include-owned-outputs"]
        extract.main()
    finally:
        sys.argv = original_argv
        url_file.unlink(missing_ok=True)
        private.rmdir()
    # Append only small, exact operational/provenance controls to the packet.
    additional = [(inputs / "job.json", "provenance/job.json")]
    additional += [(inputs / "original-controls" / p, "provenance/original-controls/" + p)
                   for p in configuration["standard_controls"]]
    additional += [(REPO_ROOT / p, "provenance/collector-controls/" + p)
                   for p in configuration["pinned_files"]]
    additional.append((configuration_path, "provenance/collector-target.json"))
    for source, relative in additional:
        destination = output / relative
        destination.parent.mkdir(parents=True, exist_ok=True)
        with source.open("rb") as origin, destination.open("xb") as saved:
            saved.write(origin.read())
    files = {}
    for path in sorted(output.rglob("*")):
        extract.require(not path.is_symlink(), "Evidence must not contain links")
        if path.is_file():
            files[path.relative_to(output).as_posix()] = {
                "sha256": digest(path), "bytes": path.stat().st_size}
    extract.require(sum(v["bytes"] for v in files.values()) <= 100 * CHUNK,
                    "Selected packet exceeds its total saved-file budget")
    collection = {
        "schema": "composition-preglue-hosted-collector-9bf8/v1",
        "acceptance": "transport-only-original-standard-compiler-and-contract-review-still-required",
        "original_target": target, "original_integration_sha": integration,
        "original_job_id": job["id"], "original_artifact_id": artifact["id"],
        "collector_source_commit": own_commit,
        "collector_producer": {name: os.environ.get(name) for name in (
            "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
            "GITHUB_WORKFLOW_SHA", "GITHUB_EVENT_NAME", "GITHUB_SHA", "GITHUB_REF")},
        "signed_storage_url_saved": False, "borrowed_cache_files_exported": False,
        "files": files}
    write_json(output / "collection.json", collection)
    upload = state / "upload"
    upload.mkdir()
    archive_path = upload / "evidence.tar.gz"
    with tarfile.open(archive_path, "w:gz", compresslevel=6) as archive:
        for path in sorted(output.rglob("*")):
            if path.is_file():
                relative = path.relative_to(output).as_posix()
                archive.add(path, arcname=relative, recursive=False)
                if relative in files:
                    extract.require(digest(path) == files[relative]["sha256"],
                                    "Evidence changed during final packaging")
    extract.require(archive_path.stat().st_size <= 128 * CHUNK,
                    "Selected packet exceeds the transfer budget")
    checksum = digest(archive_path)
    (upload / "evidence.sha256").write_text(checksum + "  evidence.tar.gz\n")
    write_json(upload / "collection.json", collection)
    print(json.dumps({"packet_sha256": checksum, "packet_bytes": archive_path.stat().st_size,
                      "original_run": target["run_id"], "original_head": target["head_sha"],
                      "acceptance": collection["acceptance"]}), flush=True)


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        # Never display a signed URL if a transport exception includes one.
        message = re.sub(r"https?://\S+", "[redacted URL]", str(error))
        print(json.dumps({"status": "collector-failed", "error": type(error).__name__,
                          "message": message}), file=sys.stderr)
        raise SystemExit(1)
