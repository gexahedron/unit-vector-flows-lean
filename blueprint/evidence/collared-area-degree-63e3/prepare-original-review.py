#!/usr/bin/env python3
"""Prepare independently pinned original evidence. Never execute Lean or archive code."""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
import shutil
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
from pathlib import Path


class ReviewError(Exception):
    pass


def require(condition, message):
    if not condition:
        raise ReviewError(message)


def file_hash(path):
    digest = hashlib.sha256()
    with Path(path).open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            digest.update(chunk)
    return digest.hexdigest()


def write_json(path, value):
    with Path(path).open("x", encoding="utf-8") as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, response, code, message, headers, new_url):
        return None


def download(url, destination, label, limit, token=None):
    """Follow HTTPS redirects without forwarding API credentials to another host."""
    opener = urllib.request.build_opener(NoRedirect)
    current = url
    for _ in range(8):
        parsed = urllib.parse.urlsplit(current)
        require(parsed.scheme == "https" and parsed.hostname
                and parsed.username is None and parsed.password is None,
                f"Unsafe transport for {label}")
        headers = {"User-Agent": "collared-area-original-review-63e3"}
        if token is not None and parsed.hostname == "api.github.com":
            headers.update({
                "Authorization": "Bearer " + token,
                "Accept": "application/vnd.github+json",
                "X-GitHub-Api-Version": "2022-11-28",
            })
        request = urllib.request.Request(current, headers=headers)
        try:
            response = opener.open(request, timeout=120)
        except urllib.error.HTTPError as error:
            if error.code in (301, 302, 303, 307, 308):
                target = error.headers.get("Location")
                require(bool(target), f"Missing redirect for {label}")
                current = urllib.parse.urljoin(current, target)
                error.close()
                continue
            raise ReviewError(f"HTTP {error.code} while retrieving {label}") from None
        except (urllib.error.URLError, TimeoutError):
            raise ReviewError(f"Transport failed while retrieving {label}") from None
        with response:
            require(response.status == 200, f"Unexpected response for {label}")
            digest = hashlib.sha256()
            count = 0
            with Path(destination).open("xb") as stream:
                while True:
                    try:
                        chunk = response.read(1024 * 1024)
                    except (OSError, TimeoutError):
                        raise ReviewError(f"Read failed while retrieving {label}") from None
                    if not chunk:
                        break
                    count += len(chunk)
                    require(count <= limit, f"Download budget exceeded for {label}")
                    digest.update(chunk)
                    stream.write(chunk)
            return {"bytes": count, "sha256": digest.hexdigest()}
    raise ReviewError(f"Too many redirects for {label}")


def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--profile", type=Path, required=True)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--out", type=Path, required=True)
    parser.add_argument("--release", type=Path, required=True)
    args = parser.parse_args()
    profile = json.loads(args.profile.read_text(encoding="utf-8"))
    require(profile["schema"] == "collared-area-original-reader-profile-v1",
            "Unexpected external profile schema")
    require(profile["repository"] == "gexahedron/unit-vector-flows-lean",
            "Unexpected original repository")
    token = os.environ.get("GH_TOKEN")
    require(bool(token), "A read-only GitHub Actions token is required")
    require(shutil.which("tar") is not None and shutil.which("zstd") is not None,
            "The hosted runner must provide tar and zstd")
    args.out.mkdir(parents=True, exist_ok=True)
    args.release.parent.mkdir(parents=True, exist_ok=True)
    api = "https://api.github.com/repos/" + profile["repository"]
    run = profile["run"]
    artifact = profile["artifact"]
    fetched = {}

    def fetch_json(label, suffix):
        path = args.out / (label + ".json")
        fetched[label] = download(api + suffix, path, label, 8 * 1024 * 1024, token)
        return json.loads(path.read_text(encoding="utf-8"))

    original_artifact = fetch_json("artifact-api", f"/actions/artifacts/{artifact['id']}")
    require(original_artifact["id"] == artifact["id"]
            and original_artifact["name"] == artifact["name"]
            and original_artifact["size_in_bytes"] == artifact["zip_bytes"]
            and original_artifact["digest"] == "sha256:" + artifact["zip_sha256"]
            and original_artifact["expired"] is False,
            "Original artifact metadata differs from the external pin")
    require(original_artifact["workflow_run"]["id"] == run["id"]
            and original_artifact["workflow_run"]["head_sha"] == profile["source_commit"],
            "Original artifact producer mismatch")

    original_run = fetch_json("producer-run-api",
                              f"/actions/runs/{run['id']}/attempts/{run['attempt']}")
    require(original_run["id"] == run["id"]
            and original_run["run_attempt"] == run["attempt"]
            and original_run["head_sha"] == profile["source_commit"]
            and original_run["head_branch"] == run["head_branch"]
            and original_run["event"] == run["event"]
            and original_run["workflow_id"] == run["workflow_id"]
            and original_run["repository"]["full_name"] == profile["repository"]
            and original_run["status"] == "completed"
            and original_run["conclusion"] == "success",
            "Original run/attempt/source identity or successful conclusion differs")

    original_job = fetch_json("producer-job-api", f"/actions/jobs/{run['job_id']}")
    require(original_job["id"] == run["job_id"]
            and original_job["run_id"] == run["id"]
            and original_job.get("run_attempt", run["attempt"]) == run["attempt"]
            and original_job["status"] == "completed"
            and original_job["conclusion"] == "success",
            "Original successful job identity differs")
    steps = {step["number"]: step for step in original_job["steps"]}
    require(all(steps.get(number, {}).get("conclusion") == "success"
                for number in (12, 13, 14, 15, 16)),
            "Original fresh build/evidence/verification/upload/cache steps did not all succeed")

    fetched["original_zip"] = download(
        api + f"/actions/artifacts/{artifact['id']}/zip",
        args.out / "original.zip", "original artifact ZIP",
        artifact["zip_bytes"], token)
    require(fetched["original_zip"] == {
                "bytes": artifact["zip_bytes"], "sha256": artifact["zip_sha256"]},
            "Original ZIP bytes differ from the externally supplied API digest")
    fetched["producer_job_log"] = download(
        api + f"/actions/jobs/{run['job_id']}/logs",
        args.out / "producer-job.log", "original producer job log",
        16 * 1024 * 1024, token)
    log = (args.out / "producer-job.log").read_text(encoding="utf-8-sig")
    checked = (f"Checked integration {profile['integration_commit']} against actual base "
               f"{profile['checked_base_commit']}; event base {profile['event_base_commit']}")
    require(checked in log, "Original log does not confirm the pinned integration/base/event base")
    require(profile["compiler"]["version"] in log,
            "Original log does not confirm the pinned complete Lean version")
    compiler_prefix = str(Path(profile["compiler"]["path"]).parent.parent)
    require(compiler_prefix in log,
            "Original log does not confirm the pinned Lean installation root")

    git_env = dict(os.environ)
    basic = base64.b64encode(("x-access-token:" + token).encode()).decode("ascii")
    git_env.update({
        "GIT_TERMINAL_PROMPT": "0",
        "GIT_CONFIG_COUNT": "1",
        "GIT_CONFIG_KEY_0": "http.https://github.com/.extraheader",
        "GIT_CONFIG_VALUE_0": "AUTHORIZATION: basic " + basic,
    })
    commits = [profile[key] for key in (
        "source_commit", "integration_commit", "checked_base_commit", "event_base_commit")]
    result = subprocess.run(
        ["git", "fetch", "--quiet", "--no-tags", "origin", *commits],
        cwd=args.repo, env=git_env, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    require(result.returncode == 0, "Read-only fetch of original Git objects failed")
    # No credentials are persisted; downstream reader receives no token.
    del git_env, basic
    git_objects = {}
    for commit in commits:
        result = subprocess.run(["git", "cat-file", "-t", commit], cwd=args.repo,
                                stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        require(result.returncode == 0 and result.stdout.strip() == b"commit",
                "An original pinned Git commit is unavailable")
        git_objects[commit] = "commit"
    result = subprocess.run(
        ["git", "rev-list", "--parents", "-n", "1", profile["integration_commit"]],
        cwd=args.repo, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    require(result.returncode == 0, "Cannot read original integration parents")
    require(result.stdout.decode().split()
            == [profile["integration_commit"], *profile["ordered_parents"]],
            "Original integration has different ordered parents")
    result = subprocess.run(
        ["git", "merge-base", "--is-ancestor", profile["event_base_commit"],
         profile["checked_base_commit"]], cwd=args.repo,
        stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    require(result.returncode == 0, "Original event base is not an ancestor of the checked base")

    fetched["official_release"] = download(
        profile["compiler"]["official_archive_url"], args.release,
        "official pinned Lean release", 4 * 1024 * 1024 * 1024)
    require(fetched["official_release"]["sha256"]
            == profile["compiler"]["official_archive_sha256"],
            "Official Lean release archive digest differs")
    compiler = args.out / "official-lean-bin"
    with compiler.open("xb") as stream:
        result = subprocess.run(
            ["tar", "--zstd", "-xOf", str(args.release),
             profile["compiler"]["official_archive_member"]],
            stdout=stream, stderr=subprocess.PIPE)
    require(result.returncode == 0, "Cannot read pinned bin/lean from the official release")
    compiler.chmod(0o600)
    require(compiler.stat().st_size <= 512 * 1024 * 1024,
            "Unexpected official compiler binary size")
    require(file_hash(compiler) == profile["compiler"]["sha256"],
            "Official compiler binary digest differs")
    fetched["official_compiler"] = {
        "bytes": compiler.stat().st_size, "sha256": file_hash(compiler),
        "executed": False,
    }
    report = {
        "schema": "collared-area-original-review-inputs-v1",
        "acceptance": "none",
        "profile_sha256": file_hash(args.profile),
        "review_commit": os.environ.get("REVIEW_HEAD_SHA"),
        "review_run_id": os.environ.get("GITHUB_RUN_ID"),
        "review_run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "original_source_commit": profile["source_commit"],
        "original_integration_commit": profile["integration_commit"],
        "original_checked_base_commit": profile["checked_base_commit"],
        "original_event_base_commit": profile["event_base_commit"],
        "original_run": run,
        "fetched": fetched,
        "git_objects": git_objects,
        "log_confirms_integration_base_event_base": True,
        "log_confirms_lean_version_and_installation_root": True,
        "lean_or_lake_executed": False,
        "archive_code_executed": False,
        "proof_source_changed": False,
        "note": "Original log bytes are preserved and hashed as fetched. Earlier local text "
                "checkpoint added one newline; its hash is not substituted for raw API bytes.",
    }
    write_json(args.out / "preparation.json", report)
    print("COLLARED_AREA_ORIGINAL_REVIEW_INPUTS " + json.dumps(report, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except ReviewError as error:
        print("Original evidence preparation failed: " + str(error), file=sys.stderr)
        raise SystemExit(1)
