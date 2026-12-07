#!/usr/bin/env python3
"""Read-only authenticated transport for one immutable completed proof artifact."""
import json
import os
from pathlib import Path
import re
import subprocess
from review import COMPILER, REPOSITORY, REPOSITORY_ID, BRANCH, WORKFLOW, require, unique_json, sha_file, git_head

REVIEW_BRANCH = "codex/continuation-universal-evidence-review-20261206-215c"
ROOT = Path(__file__).resolve().parents[3]
PIN = Path(__file__).with_name("expected-review.json")

def api(path):
    return unique_json(subprocess.check_output(["gh", "api", "repos/" + REPOSITORY + "/" + path]))

def main():
    require(os.environ.get("GITHUB_ACTIONS") == "true"
            and os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted"
            and os.environ.get("RUNNER_OS") == "Linux", "Use the owned isolated hosted reviewer")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_EVENT_NAME") == "pull_request"
            and os.environ.get("GITHUB_HEAD_REF") == REVIEW_BRANCH
            and os.environ.get("GITHUB_BASE_REF") == "main", "Unexpected review event")
    event = unique_json(Path(os.environ["GITHUB_EVENT_PATH"]).read_bytes())
    require(event["pull_request"]["head"]["repo"]["full_name"] == REPOSITORY
            and git_head(ROOT) == event["pull_request"]["head"]["sha"], "Reviewer checkout/event head differs")
    pin = unique_json(PIN.read_bytes())
    require(set(pin) == {"schema", "repository", "producer_run_id", "producer_run_attempt",
                        "producer_helper_commit", "proof_source_commit", "artifact_id",
                        "artifact_bytes", "artifact_sha256"}, "Unexpected review pin fields")
    require(pin["schema"] == "continuation-universal-independent-review-pin/v1"
            and pin["repository"] == REPOSITORY, "Review pin scope differs")
    for key in ("producer_run_id", "producer_run_attempt", "artifact_id", "artifact_bytes"):
        require(type(pin[key]) is int and pin[key] > 0, "Invalid positive integer pin: " + key)
    require(pin["artifact_bytes"] <= 96 * 1024 * 1024, "This reviewer accepts only the small evidence artifact")
    for key in ("producer_helper_commit", "proof_source_commit"):
        require(isinstance(pin[key], str) and re.fullmatch(r"[0-9a-f]{40}", pin[key]), "Invalid commit pin: " + key)
    require(re.fullmatch(r"[0-9a-f]{64}", pin["artifact_sha256"]), "Invalid archive digest pin")
    run = api("actions/runs/" + str(pin["producer_run_id"]))
    artifact = api("actions/artifacts/" + str(pin["artifact_id"]))
    require(run["id"] == pin["producer_run_id"] and run["run_attempt"] == pin["producer_run_attempt"]
            and run["head_sha"] == pin["producer_helper_commit"]
            and run["status"] == "completed" and run["conclusion"] == "success", "Producer is not the pinned successful run")
    require(run["repository"]["full_name"] == run["head_repository"]["full_name"] == REPOSITORY
            and run["repository"]["id"] == run["head_repository"]["id"] == REPOSITORY_ID
            and run["event"] == "pull_request" and run["path"] == WORKFLOW
            and run["head_branch"] == BRANCH, "Unexpected producer repository/workflow/branch")
    arun = artifact["workflow_run"]
    require(artifact["id"] == pin["artifact_id"] and not artifact["expired"]
            and artifact["size_in_bytes"] == pin["artifact_bytes"]
            and artifact["digest"] == "sha256:" + pin["artifact_sha256"]
            and arun["id"] == run["id"] and arun["head_sha"] == run["head_sha"]
            and arun["repository_id"] == arun["head_repository_id"] == REPOSITORY_ID
            and arun["head_branch"] == BRANCH
            and artifact["name"] == f"continuation-universal-evidence-{run['id']}-{run['run_attempt']}",
            "Artifact provider identity/pins differ")
    directory = Path(os.environ["RUNNER_TEMP"]) / "continuation-universal-evidence-review"
    require(not directory.exists(), "Refusing an existing review workspace")
    directory.mkdir()
    (directory / "provider.json").write_text(json.dumps({"run": run, "artifact": artifact}, indent=2, sort_keys=True) + "\n")
    archive = directory / "evidence.zip"
    with archive.open("xb") as output:
        subprocess.run(["gh", "api", "repos/" + REPOSITORY + "/actions/artifacts/" + str(pin["artifact_id"]) + "/zip"],
                       stdout=output, check=True)
    require(archive.stat().st_size == pin["artifact_bytes"] and sha_file(archive) == pin["artifact_sha256"],
            "Downloaded ZIP bytes differ")
    with Path(os.environ["GITHUB_OUTPUT"]).open("a") as output:
        for key in ("proof_source_commit", "producer_helper_commit"):
            output.write(key + "=" + pin[key] + "\n")
    print("CONTINUATION_EVIDENCE_PROVIDER_VERIFIED " + json.dumps(
        {"producer_run_id": run["id"], "artifact_id": artifact["id"],
         "archive_bytes": artifact["size_in_bytes"], "archive_sha256": pin["artifact_sha256"],
         "proof_source_commit": pin["proof_source_commit"], "producer_helper_commit": pin["producer_helper_commit"]},
        sort_keys=True), flush=True)

if __name__ == "__main__":
    main()
