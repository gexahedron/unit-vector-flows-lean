#!/usr/bin/env python3
"""Read-only, source-pinned review of one successful hosted Lean evidence artifact."""
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import select
import shutil
import stat
import subprocess
import sys
import time
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
REVIEW_BRANCH = "codex/stage-coherent-independent-review-20261206-d525"
REVIEW_WORKFLOW = ".github/workflows/ordinary-coherent-independent-review.yml"
FREEZE_BLOB = "a9fa4c1fc70fc993ab8fa20f3abb384047fc26c3"
FREEZE_SHA256 = "7206eb22860abf8fd69e8707542dce6c202dff0a7f9ecaaaa639c0be18473662"
VERIFIER_BLOB = "299613606b0151b879ca517bf4a2ec2f9b623e4a"
VERIFIER_SHA256 = "b0f58651549dcffd41b5bf9f7c8f8a43a5fb5e646a65102fc85ac4046a35a933"
EXPECTED_PROOF = "1d3523cb444d772d524f7ac821d1b3bde323a6bc"
EXPECTED_HELPER = "8b746b2ab7855c26b802a2fd9249c4abfa4e73a0"
EXPECTED_SPEC_SHA256 = "fa11b3b3b8155abf40dc84e8c0b4735fee714f990707c6aa435a038102584542"
EXPECTED_RUN = 47737457994
EXPECTED_ATTEMPT = 1
MAX_ARTIFACT_BYTES = 256 * 1024 * 1024
MAX_EXTRACTED_BYTES = 4_000_000_000
MAX_MEMBER_BYTES = 512 * 1024 * 1024
MAX_ZIP_MEMBERS = 50000
MAX_WAIT_SECONDS = 330 * 60


def require(ok, message):
    if not ok:
        raise RuntimeError(message)


def parse_json(raw):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    def invalid(value):
        raise ValueError("Non-finite JSON value: " + value)
    return json.loads(raw, object_pairs_hook=unique, parse_constant=invalid)


def sha(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as handle:
        for chunk in iter(lambda: handle.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


def api(path):
    raw = subprocess.check_output(
        ["gh", "api", "--hostname", "github.com", "--method", "GET", "repos/" + REPO + "/" + path],
        timeout=120)
    require(len(raw) <= 64 * 1024 * 1024, "Provider JSON exceeds bound")
    return parse_json(raw)


def fetch_blob(blob, digest, destination, maximum):
    require(re.fullmatch(r"[0-9a-f]{40}", blob), "Exact verifier/freeze blob pin is required")
    response = api("git/blobs/" + blob)
    require(response["sha"] == blob and response["encoding"] == "base64",
            "Blob provider identity or encoding differs")
    data = base64.b64decode(response["content"].replace("\n", ""), validate=True)
    require(len(data) == response["size"] and 0 < len(data) <= maximum,
            "Blob size differs or exceeds bound")
    require(hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest() == blob,
            "Blob bytes differ from Git object identity")
    require(hashlib.sha256(data).hexdigest() == digest, "Reviewed blob SHA-256 differs")
    destination.write_bytes(data)
    return response


def guard_checkout():
    require(os.environ.get("GITHUB_ACTIONS") == "true"
            and os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted"
            and os.environ.get("RUNNER_OS") == "Linux", "Use an isolated hosted Linux runner")
    require(os.environ.get("GITHUB_REPOSITORY") == REPO
            and os.environ.get("GITHUB_EVENT_NAME") == "pull_request"
            and os.environ.get("GITHUB_HEAD_REF") == REVIEW_BRANCH
            and os.environ.get("GITHUB_BASE_REF") == "main", "Unexpected verification-only PR")
    event = parse_json(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    require(event["pull_request"]["head"]["repo"]["full_name"] == REPO,
            "The review head must belong to this same repository")
    checkout = Path(__file__).resolve().parents[3]
    head = subprocess.check_output(["git", "-C", str(checkout), "rev-parse", "HEAD"], text=True).strip()
    require(head == event["pull_request"]["head"]["sha"], "Review checkout differs from exact event head")
    return checkout, head


def validate_run(run, freeze):
    require(run["id"] == EXPECTED_RUN and run["run_attempt"] == EXPECTED_ATTEMPT
            and run["head_sha"] == EXPECTED_HELPER
            and run["event"] == "pull_request"
            and run["path"] == freeze["workflow_path"]
            and run["repository"]["full_name"] == REPO
            and run["repository"]["id"] == freeze["repository_id"]
            and run["head_repository"]["id"] == freeze["repository_id"],
            "Proof-run provider identity differs from trusted freeze")


def wait_for_success(freeze, work):
    deadline = time.monotonic() + MAX_WAIT_SECONDS
    last = None
    while True:
        run = api("actions/runs/" + str(EXPECTED_RUN))
        validate_run(run, freeze)
        write_json(work / "run.json", run)
        state = (run["status"], run.get("conclusion"))
        if state != last:
            print(json.dumps({"proof_run": EXPECTED_RUN, "status": state[0], "conclusion": state[1]}), flush=True)
            last = state
        if run["status"] == "completed":
            require(run["conclusion"] == "success", "Pinned proof run did not succeed; no evidence acceptance")
            return run
        require(time.monotonic() + 30 <= deadline, "Bounded wait for the pinned proof run expired")
        time.sleep(30)


def download_artifact(artifact, destination, stderr_path):
    expected = artifact["size_in_bytes"]
    digest = artifact["digest"]
    require(type(expected) is int and 0 < expected <= MAX_ARTIFACT_BYTES
            and isinstance(digest, str) and re.fullmatch(r"sha256:[0-9a-f]{64}", digest),
            "Small evidence artifact size or provider digest is invalid")
    command = ["gh", "api", "--hostname", "github.com", "--method", "GET",
               "repos/" + REPO + "/actions/artifacts/" + str(artifact["id"]) + "/zip"]
    deadline = time.monotonic() + 300
    count = 0
    with stderr_path.open("xb") as errors, destination.open("xb") as output:
        process = subprocess.Popen(command, stdout=subprocess.PIPE, stderr=errors)
        try:
            while True:
                left = deadline - time.monotonic()
                require(left > 0, "Evidence download exceeded time bound")
                ready, _, _ = select.select([process.stdout], [], [], min(30, left))
                if not ready:
                    continue
                chunk = os.read(process.stdout.fileno(), 1024 * 1024)
                if not chunk:
                    break
                count += len(chunk)
                require(count <= expected, "Evidence download exceeds its authenticated declared size")
                output.write(chunk)
            require(process.wait(timeout=30) == 0, "GitHub evidence download failed")
        finally:
            if process.poll() is None:
                process.kill()
                process.wait(timeout=30)
    require(count == expected and sha(destination) == digest.removeprefix("sha256:"),
            "Downloaded evidence ZIP differs from provider size or SHA-256")


def candidate_workflow_commit(archive):
    # This function is called only after the complete outer archive hash matches.
    names = set()
    total = 0
    with zipfile.ZipFile(archive) as source:
        entries = source.infolist()
        require(0 < len(entries) <= MAX_ZIP_MEMBERS, "Unexpected evidence ZIP member count")
        for entry in entries:
            name = entry.filename
            normalized = name[:-1] if entry.is_dir() else name
            path = PurePosixPath(normalized)
            require(normalized and normalized != "." and not path.is_absolute()
                    and ".." not in path.parts and "." not in path.parts
                    and str(path) == normalized and name not in names and "\\" not in name
                    and all(ord(c) >= 32 for c in name) and not entry.flag_bits & 1,
                    "Unsafe, encrypted or duplicate evidence ZIP member")
            names.add(name)
            mode = stat.S_IFMT(entry.external_attr >> 16)
            if entry.is_dir():
                require(mode in {0, stat.S_IFDIR}, "Unsafe evidence ZIP directory")
                continue
            require(mode in {0, stat.S_IFREG}, "Linked or special evidence ZIP member")
            total += entry.file_size
            require(0 <= entry.file_size <= MAX_MEMBER_BYTES and total <= MAX_EXTRACTED_BYTES,
                    "Evidence ZIP exceeds its uncompressed bound")
        member = "ordinary-coherent-acceptance-candidate.json"
        require(member in names and source.getinfo(member).file_size <= 16 * 1024 * 1024,
                "Bounded completed acceptance candidate is absent")
        candidate = parse_json(source.read(member))
    require(candidate["schema"] == "ordinary-coherent-hosted-candidate/v1"
            and candidate["status"] == "strict-checks-complete-independent-review-required"
            and candidate["proof_source_commit"] == EXPECTED_PROOF
            and str(candidate["run_id"]) == str(EXPECTED_RUN)
            and str(candidate["run_attempt"]) == str(EXPECTED_ATTEMPT)
            and re.fullmatch(r"[0-9a-f]{40}", candidate["workflow_commit"]),
            "Authenticated candidate source, run or workflow identity differs")
    return candidate["workflow_commit"]


def main():
    checkout, review_head = guard_checkout()
    work = Path(os.environ["RUNNER_TEMP"]) / "ordinary-coherent-independent-review"
    require(not work.exists(), "Refusing an existing review destination")
    work.mkdir()
    shutil.copy2(__file__, work / "review.py")
    shutil.copy2(checkout / REVIEW_WORKFLOW, work / "review-workflow.yml")
    freeze_path, verifier_path = work / "freeze.json", work / "verify-evidence.py"
    write_json(work / "freeze-blob-provider.json", fetch_blob(FREEZE_BLOB, FREEZE_SHA256, freeze_path, 1024 * 1024))
    write_json(work / "verifier-blob-provider.json", fetch_blob(VERIFIER_BLOB, VERIFIER_SHA256, verifier_path, 1024 * 1024))
    freeze = parse_json(freeze_path.read_bytes())
    require(freeze["schema"] == "ordinary-coherent-independent-freeze/v1"
            and freeze["repository"] == REPO and freeze["proof_commit"] == EXPECTED_PROOF
            and freeze["helper_commit"] == EXPECTED_HELPER and freeze["run_id"] == EXPECTED_RUN
            and freeze["run_attempt"] == EXPECTED_ATTEMPT
            and freeze["source_spec_sha256"] == EXPECTED_SPEC_SHA256,
            "Exact trusted freeze content differs")
    run = wait_for_success(freeze, work)
    listing = api("actions/runs/" + str(EXPECTED_RUN) + "/artifacts?per_page=100")
    require(listing["total_count"] <= 100, "Artifact listing is unexpectedly paginated")
    expected_name = "ordinary-coherent-evidence-" + str(EXPECTED_RUN) + "-" + str(EXPECTED_ATTEMPT)
    matches = [a for a in listing["artifacts"] if a["name"] == expected_name]
    require(len(matches) == 1, "Exactly one named proof-evidence artifact is required")
    artifact = api("actions/artifacts/" + str(matches[0]["id"]))
    require(artifact["id"] == matches[0]["id"] and artifact["name"] == expected_name
            and not artifact["expired"] and artifact["workflow_run"]["id"] == EXPECTED_RUN
            and artifact["workflow_run"]["head_sha"] == EXPECTED_HELPER
            and artifact["workflow_run"]["repository_id"] == freeze["repository_id"]
            and artifact["workflow_run"]["head_repository_id"] == freeze["repository_id"],
            "Evidence artifact provider identity differs")
    write_json(work / "artifact.json", artifact)
    archive = work / "evidence.zip"
    download_artifact(artifact, archive, work / "download.stderr.log")
    workflow_sha = candidate_workflow_commit(archive)
    commit = api("git/commits/" + workflow_sha)
    require(commit["sha"] == workflow_sha
            and (workflow_sha == EXPECTED_HELPER
                 or EXPECTED_HELPER in {p["sha"] for p in commit["parents"]}),
            "Actual workflow commit is not the pinned helper or its direct merge child")
    tree = api("git/trees/" + commit["tree"]["sha"] + "?recursive=1")
    require(tree["sha"] == commit["tree"]["sha"] and tree["truncated"] is False,
            "Actual workflow tree identity differs or is truncated")
    provider = {"schema": "ordinary-coherent-independent-provider/v1",
                "run": run, "artifact": artifact, "workflow_commit": commit, "workflow_tree": tree}
    provider_path = work / "provider.json"
    write_json(provider_path, provider)
    write_json(work / "review-context.json", {
        "review_head": review_head, "review_workflow_commit": os.environ["GITHUB_SHA"],
        "review_run": os.environ["GITHUB_RUN_ID"], "review_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
        "proof_commit": EXPECTED_PROOF, "helper_commit": EXPECTED_HELPER,
        "proof_run": EXPECTED_RUN, "proof_run_attempt": EXPECTED_ATTEMPT,
        "verifier_blob": VERIFIER_BLOB, "verifier_sha256": sha(verifier_path),
        "freeze_blob": FREEZE_BLOB, "freeze_sha256": sha(freeze_path),
        "acquisition_script_sha256": sha(work / "review.py"),
        "artifact_sha256": sha(archive), "provider_sha256": sha(provider_path)})
    report_path = work / "review.json"
    command = [sys.executable, str(verifier_path), "--freeze", str(freeze_path),
               "--provider", str(provider_path), "--evidence", str(archive),
               "--report", str(report_path)]
    with (work / "verifier.stdout.log").open("xb") as output, (work / "verifier.stderr.log").open("xb") as errors:
        result = subprocess.run(command, stdout=output, stderr=errors, timeout=600)
    if report_path.exists():
        report = parse_json(report_path.read_bytes())
        print(json.dumps(report, sort_keys=True), flush=True)
    require(result.returncode == 0 and report_path.exists(),
            "The exact independent verifier rejected the evidence or produced no report")
    require(report["status"] == "accepted" and report["proof_commit"] == EXPECTED_PROOF
            and report["helper_commit"] == EXPECTED_HELPER and report["run_id"] == EXPECTED_RUN
            and report["run_attempt"] == EXPECTED_ATTEMPT
            and report["artifact_sha256"] == sha(archive)
            and report["verifier_sha256"] == VERIFIER_SHA256
            and report["trusted_freeze_sha256"] == FREEZE_SHA256
            and report["provider_input_sha256"] == sha(provider_path),
            "Independent report identity differs from exact reviewed inputs")
    inventory = {str(p.relative_to(work)): {"bytes": p.stat().st_size, "sha256": sha(p)}
                 for p in work.rglob("*") if p.is_file()}
    write_json(work / "review-materials-manifest.json", {
        "schema": "ordinary-coherent-independent-review-materials/v1",
        "review_head": review_head, "proof_commit": EXPECTED_PROOF,
        "proof_run": EXPECTED_RUN, "files": inventory})


if __name__ == "__main__":
    main()
