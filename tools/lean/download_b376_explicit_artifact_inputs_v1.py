#!/usr/bin/env python3
"""Download only the authenticated B376 producer inputs for a report-only review."""
import argparse
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

REPO = "gexahedron/unit-vector-flows-lean"
RUN = 48449671876
ATTEMPT = 1
JOB = 148822337384
PRODUCER = "7bb4aecb9016d477abb8d6e92aa46e7f5560d845"
WORKFLOW = ".github/workflows/lean-b376-explicit-cache-check.yml"
WORKFLOW_SHA256 = "b6265dc93fcecf06c008f1f80343eb14a385b027d84dda21adcd053baf39c696"
WORKFLOW_BLOB = "6e9015657356f29f5839704738ec54e1f3bd89a5"
MAX_JSON = 8 * 1024**2
MAX_ZIP = 64 * 1024**3

def need(value, code):
    if not value:
        raise ValueError(code)

def pairs(items):
    result = {}
    for key, value in items:
        need(key not in result, "DUPLICATE_JSON_KEY")
        result[key] = value
    return result

def parse(raw):
    def reject(_):
        raise ValueError("NONFINITE_JSON")
    return json.loads(raw, object_pairs_hook=pairs, parse_constant=reject)

def capture(endpoint, target, limit):
    need(not target.exists() and type(limit) is int and limit > 0, "DOWNLOAD_TARGET")
    process = subprocess.Popen(
        ["gh", "api", "--method", "GET", endpoint],
        stdout=subprocess.PIPE, stderr=subprocess.DEVNULL)
    need(process.stdout is not None, "DOWNLOAD_STREAM")
    size = 0
    digest = hashlib.sha256()
    try:
        with target.open("xb") as output, process.stdout:
            while True:
                block = process.stdout.read(min(1024**2, limit - size + 1))
                if not block:
                    break
                size += len(block)
                need(size <= limit, "DOWNLOAD_BOUND")
                output.write(block)
                digest.update(block)
        need(process.wait() == 0, "PROVIDER_GET_FAILED")
    except BaseException:
        process.kill()
        process.wait()
        raise
    return size, digest.hexdigest()

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact-id", required=True, type=int)
    parser.add_argument("--artifact-sha256", required=True)
    args = parser.parse_args()
    need(args.artifact_id > 0 and re.fullmatch(r"[0-9a-f]{64}", args.artifact_sha256),
         "EXPECTED_ARTIFACT")
    need(os.environ.get("GITHUB_REPOSITORY") == REPO
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_REF") == "refs/heads/codex/jain-b376-artifact-review",
         "RECEIVER_CONTEXT")
    destination = Path(".b376-received-inputs")
    destination.mkdir(exist_ok=False)
    prefix = "repos/" + REPO + "/actions/"
    endpoints = {
        "producer-run.json": prefix + f"runs/{RUN}/attempts/{ATTEMPT}",
        "producer-job.json": prefix + f"jobs/{JOB}",
        "producer-artifact.json": prefix + f"artifacts/{args.artifact_id}",
    }
    values = {}
    for name, endpoint in endpoints.items():
        capture(endpoint, destination / name, MAX_JSON)
        values[name] = parse((destination / name).read_bytes())
    run, job, artifact = (values[name] for name in endpoints)
    need(run["id"] == RUN and run["run_attempt"] == ATTEMPT
         and run["head_sha"] == PRODUCER and run["path"] == WORKFLOW
         and run["head_branch"] == "codex/jain-b376-explicit-cache-check"
         and run["event"] == "push" and run["status"] == "completed"
         and run["conclusion"] == "success"
         and run["repository"]["full_name"] == REPO
         and run["head_repository"]["full_name"] == REPO, "PRODUCER_RUN")
    need(job["id"] == JOB and job["run_id"] == RUN and job["run_attempt"] == ATTEMPT
         and job["name"] == "pinned-proof" and job["status"] == "completed"
         and job["conclusion"] == "success", "PRODUCER_JOB")
    need(artifact["id"] == args.artifact_id and artifact["name"] == "lean-checkpoint-1"
         and artifact["expired"] is False
         and artifact["digest"] == "sha256:" + args.artifact_sha256
         and type(artifact["size_in_bytes"]) is int
         and 0 < artifact["size_in_bytes"] <= MAX_ZIP, "PRODUCER_ARTIFACT")
    owner = artifact["workflow_run"]
    need(owner["id"] == RUN and owner["head_sha"] == PRODUCER
         and owner["repository_id"] == run["repository"]["id"]
         and owner["head_repository_id"] == run["head_repository"]["id"],
         "PRODUCER_ARTIFACT_ORIGIN")
    archive_endpoint = prefix + f"artifacts/{args.artifact_id}/zip"
    need(artifact["archive_download_url"] == "https://api.github.com/" + archive_endpoint,
         "PRODUCER_ARTIFACT_URL")
    size, digest = capture(archive_endpoint, destination / "producer.zip",
                           artifact["size_in_bytes"])
    need(size == artifact["size_in_bytes"] and digest == args.artifact_sha256,
         "ORIGINAL_ZIP_IDENTITY")
    workflow_json = destination / "producer-workflow-response.json"
    capture("repos/" + REPO + "/contents/" + WORKFLOW + "?ref=" + PRODUCER,
            workflow_json, MAX_JSON)
    response = parse(workflow_json.read_bytes())
    need(response["type"] == "file" and response["path"] == WORKFLOW
         and response["encoding"] == "base64" and response["sha"] == WORKFLOW_BLOB,
         "PRODUCER_WORKFLOW_OBJECT")
    raw = base64.b64decode("".join(response["content"].splitlines()), validate=True)
    need(len(raw) == response["size"] == 17316
         and hashlib.sha256(raw).hexdigest() == WORKFLOW_SHA256,
         "PRODUCER_WORKFLOW_BYTES")
    with (destination / "producer-workflow.yml").open("xb") as output:
        output.write(raw)
    print("B376_INPUTS_READY " + json.dumps({
        "producer_run": RUN, "attempt": ATTEMPT, "job_id": JOB,
        "artifact_id": args.artifact_id, "zip_bytes": size,
        "zip_sha256": digest, "workflow_sha256": WORKFLOW_SHA256,
        "scope": "read-only downloaded inputs; mathematical review pending"
    }, sort_keys=True))

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        code = str(error)
        if re.fullmatch(r"[A-Z0-9_]{1,80}", code) is None:
            code = "INPUT_OR_RUNTIME_ERROR"
        print("B376_INPUTS_REFUSED " + json.dumps({"check": code}, sort_keys=True))
        sys.exit(1)
