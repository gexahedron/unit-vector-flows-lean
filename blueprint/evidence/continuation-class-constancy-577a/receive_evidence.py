#!/usr/bin/env python3
"""Run the pinned independent checker, then publish only unreferenced blobs.

No Lean compiler, tree, commit, ref, PR or mathematical-status mutation runs
here. The complete original provider ZIP remains the durable proof packet.
Every source, run, artifact and checker gate precedes the first blob POST.
The additional full Audit transcript is stored as lossless deterministic gzip.
"""
from __future__ import annotations

import base64
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/continuation-class-local-constancy-20261209-577a"
WORKFLOW = ".github/workflows/continuation-class-constancy-577a-review.yml"
EVIDENCE = "blueprint/evidence/continuation-class-constancy-577a/"
HELPER = EVIDENCE + "receive_evidence.py"
REQUEST = EVIDENCE + "hosted-review-request.json"
CHECKER = EVIDENCE + "review_evidence.py"
REVIEW = EVIDENCE + "mathematical-review.md"
CHECKER_SHA256 = "949f549d99c05cecabbcf91a498c878f396328cd84b68172c2f8565f1a925495"
AUDIT = "JainFirst.Unconditional.ContinuationClassLocalConstancy.Audit"
AUDIT_LOG = "run/logs/" + AUDIT + ".log"
AUDIT_GZIP = AUDIT_LOG + ".gz"
MAX_ZIP_BYTES = 90 * 1024**2
MAX_BLOB_BYTES = 90 * 1024**2
MAX_TOTAL_BLOB_BYTES = 512 * 1024**2
MAX_RECEIPT_BYTES = 512 * 1024
TAR_FILES = ("run/plan.json", "run/summary.json", "run/strict-results.json",
             "run/strict-inherited.json", AUDIT_LOG)
AUTHORITY_FILES = ("official-run.json", "official-artifacts.json", "official-artifact.json",
                   "baseline-official-run.json", "baseline-official-artifact.json",
                   "checker-command.json")
BLOB_FILES = frozenset(("original-artifact.zip", "independent-acceptance.json",
                       "producer-manifest.json")
                       + tuple(AUDIT_GZIP if name == AUDIT_LOG else name for name in TAR_FILES)
                       + AUTHORITY_FILES)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def invalid_constant(value):
    raise ValueError("Non-finite JSON constant: " + value)


def js(raw):
    return json.loads(raw, object_pairs_hook=unique_keys, parse_constant=invalid_constant)


def record(raw):
    return {"bytes": len(raw), "sha256": sha(raw),
            "git_blob_sha1": hashlib.sha1(
                b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def git(repo, *arguments):
    return subprocess.check_output(["git", *arguments], cwd=repo)


def consumer_guard(repo):
    source = git(repo, "rev-parse", "HEAD").decode().strip()
    require(re.fullmatch(r"[0-9a-f]{40}", source), "Invalid receiver source commit")
    expected = {
        "GITHUB_ACTIONS": "true", "GITHUB_REPOSITORY": REPOSITORY,
        "GITHUB_EVENT_NAME": "push", "GITHUB_REF": "refs/heads/" + BRANCH,
        "GITHUB_SHA": source, "GITHUB_WORKFLOW_SHA": source,
        "GITHUB_WORKFLOW_REF": REPOSITORY + "/" + WORKFLOW + "@refs/heads/" + BRANCH,
    }
    require(all(os.environ.get(key) == value for key, value in expected.items()),
            "Receiver is not the exact authorized own-branch push workflow")
    require(all(re.fullmatch(r"[1-9][0-9]*", os.environ.get(key, ""))
                for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")),
            "Receiver run/attempt identity is missing")
    require(Path(__file__).resolve() == repo / HELPER, "Receiver helper path differs")
    controls = {}
    for path in (HELPER, WORKFLOW, REQUEST, CHECKER, REVIEW):
        raw = (repo / path).read_bytes()
        require(raw == git(repo, "show", source + ":" + path),
                "Receiver control differs from its exact Git source: " + path)
        controls[path] = record(raw)
    require(controls[CHECKER]["sha256"] == CHECKER_SHA256,
            "Independent checker source changed")
    return source, controls


def main():
    repo = Path.cwd().resolve()
    receiver_source, controls = consumer_guard(repo)
    request = js((repo / REQUEST).read_bytes())
    require(set(request) == {"schema", "source_commit", "integration_base", "run_id",
                             "run_attempt", "checker_sha256", "review_git_blob",
                             "maximum_original_zip_bytes"}
            and request["schema"] == "continuation-class-constancy-hosted-review-request-577a/v2",
            "Unknown or incomplete review request schema")
    for key in ("source_commit", "integration_base", "review_git_blob"):
        require(isinstance(request[key], str) and re.fullmatch(r"[0-9a-f]{40}", request[key]),
                "Invalid pinned Git identity")
    run_id, attempt = request["run_id"], request["run_attempt"]
    require(type(run_id) is type(attempt) is int and run_id > 0 and attempt > 0,
            "Invalid pinned proof run or attempt")
    require(request["checker_sha256"] == CHECKER_SHA256,
            "Request must use the independently reviewed unchanged checker")
    require(controls[REVIEW]["git_blob_sha1"] == request["review_git_blob"],
            "Mathematical review source changed")
    require(type(request["maximum_original_zip_bytes"]) is int
            and 0 < request["maximum_original_zip_bytes"] <= MAX_ZIP_BYTES,
            "Original ZIP storage budget must be positive and at most 90 MiB")
    directory = repo / ".independent-review-577a"
    directory.mkdir(exist_ok=False)

    def api(endpoint, filename):
        raw = subprocess.check_output(["gh", "api", endpoint], cwd=repo)
        (directory / filename).write_bytes(raw)
        return js(raw)

    run = api(f"repos/{REPOSITORY}/actions/runs/{run_id}/attempts/{attempt}", "official-run.json")
    require(run["id"] == run_id and run["run_attempt"] == attempt
            and run["head_sha"] == request["source_commit"]
            and run["status"] == "completed" and run["conclusion"] == "success",
            "The exact requested proof run has not completed successfully")
    listing = api(f"repos/{REPOSITORY}/actions/runs/{run_id}/artifacts?per_page=100",
                  "official-artifacts.json")
    require(listing["total_count"] == len(listing["artifacts"]),
            "Incomplete official artifact listing")
    expected_name = f"continuation-class-constancy-577a-{run_id}-{attempt}"
    matches = [row for row in listing["artifacts"] if row["name"] == expected_name]
    require(len(matches) == 1, "Exact proof artifact is missing or ambiguous")
    artifact_id = matches[0]["id"]
    require(type(artifact_id) is int and artifact_id > 0, "Invalid artifact identity")
    artifact = api(f"repos/{REPOSITORY}/actions/artifacts/{artifact_id}", "official-artifact.json")
    require(artifact == matches[0], "Official artifact changed between listing and lookup")
    require(type(artifact["size_in_bytes"]) is int
            and 0 < artifact["size_in_bytes"] <= request["maximum_original_zip_bytes"],
            "Original proof ZIP exceeds its explicit storage bound; no acceptance or publication claimed")
    api(f"repos/{REPOSITORY}/actions/runs/48169698680/attempts/1", "baseline-official-run.json")
    api(f"repos/{REPOSITORY}/actions/artifacts/16223281123", "baseline-official-artifact.json")
    archive = directory / "original-artifact.zip"
    with archive.open("xb") as output:
        subprocess.run(["gh", "api", f"repos/{REPOSITORY}/actions/artifacts/{artifact_id}/zip"],
                       cwd=repo, stdout=output, check=True)
    require(archive.stat().st_size == artifact["size_in_bytes"]
            and archive.stat().st_size <= request["maximum_original_zip_bytes"],
            "Downloaded proof ZIP violates its provider identity or storage bound")

    checker, review = repo / CHECKER, repo / REVIEW
    report = directory / "independent-acceptance.json"
    argv = [sys.executable, str(checker), "--repo", str(repo), "--artifact", str(archive),
            "--run-json", str(directory / "official-run.json"),
            "--artifact-json", str(directory / "official-artifact.json"),
            "--commit", request["source_commit"], "--run-id", str(run_id), "--attempt", str(attempt),
            "--base", request["integration_base"], "--review", str(review), "--output", str(report),
            "--baseline-run-json", str(directory / "baseline-official-run.json"),
            "--baseline-artifact-json", str(directory / "baseline-official-artifact.json")]
    (directory / "checker-command.json").write_bytes(encoded({"argv": argv}))
    # The pinned checker independently verifies the whole provider ZIP, tar
    # inventory, exact Git sources, every fresh receipt and the exhaustive audit.
    subprocess.run(argv, cwd=repo, check=True)
    accepted = js(report.read_bytes())
    require(accepted["schema"] == "continuation-class-constancy-independent-acceptance-577a/v1"
            and accepted["status"] == "accepted"
            and accepted["source_commit"] == request["source_commit"]
            and accepted["integration_base"] == request["integration_base"]
            and accepted["independent_checker_sha256"] == CHECKER_SHA256
            and accepted["official_run"]["id"] == run_id
            and accepted["official_run"]["attempt"] == attempt
            and accepted["artifact"]["id"] == artifact_id
            and accepted["mathematical_review"]["review_sha256"] == controls[REVIEW]["sha256"],
            "Pinned independent checker did not accept the exact requested source/run/review")

    # Only read authenticated members. Never extract or execute transported files.
    with zipfile.ZipFile(archive) as zipped:
        manifest_raw = zipped.read("manifest.json")
        compressed = zipped.read("evidence.tar.gz")
    manifest = js(manifest_raw)
    selected = {"original-artifact.zip": archive.read_bytes(),
                "independent-acceptance.json": report.read_bytes(),
                "producer-manifest.json": manifest_raw}
    gzip_storage = None
    with tarfile.open(fileobj=io.BytesIO(compressed), mode="r:gz") as tar:
        for name in TAR_FILES:
            stream = tar.extractfile(name)
            require(stream is not None, "Accepted packet omitted required durable evidence")
            with stream:
                raw = stream.read()
            item = manifest["files"][name]
            require(item["bytes"] == len(raw) and item["sha256"] == sha(raw),
                    "Durable member differs from the accepted manifest: " + name)
            if name == AUDIT_LOG:
                # Preserve and validate the complete original text before encoding it.
                raw.decode("utf-8")
                buffer = io.BytesIO()
                with gzip.GzipFile(filename="", mode="wb", fileobj=buffer,
                                   compresslevel=6, mtime=0) as target:
                    target.write(raw)
                payload = buffer.getvalue()
                restored = gzip.decompress(payload)
                require(restored == raw and len(restored) == item["bytes"]
                        and sha(restored) == item["sha256"],
                        "Complete Audit gzip round-trip differs from the accepted original")
                selected[AUDIT_GZIP] = payload
                gzip_storage = {
                    "path": AUDIT_GZIP, "encoding": "gzip", "original_tar_member": AUDIT_LOG,
                    "uncompressed_bytes": item["bytes"], "uncompressed_sha256": item["sha256"],
                    "compressed_bytes": len(payload), "compressed_sha256": sha(payload),
                    "parameters": {"filename": "", "mtime": 0, "compresslevel": 6},
                    "complete_roundtrip_verified": True,
                }
                del restored
            else:
                selected[name] = raw
    for name in AUTHORITY_FILES:
        selected[name] = (directory / name).read_bytes()
    require(gzip_storage is not None and set(selected) == BLOB_FILES and len(selected) == 14,
            "Incomplete or unexpected durable publication inventory")
    require(all(len(raw) <= MAX_BLOB_BYTES for raw in selected.values())
            and sum(map(len, selected.values())) <= MAX_TOTAL_BLOB_BYTES,
            "Independent acceptance is retained locally, but complete blob storage exceeds its bound")
    for name, raw in selected.items():
        if name not in {"original-artifact.zip", AUDIT_GZIP}:
            raw.decode("utf-8")
    require(sha(selected["original-artifact.zip"]) == accepted["artifact"]["zip_sha256"],
            "Original ZIP changed after independent acceptance")
    require(sha(selected["official-run.json"]) == accepted["official_run"]["metadata_sha256"]
            and sha(selected["official-artifact.json"]) == accepted["artifact"]["metadata_sha256"],
            "Official authority changed after independent acceptance")
    require(consumer_guard(repo) == (receiver_source, controls),
            "Receiver controls changed before durable publication")
    files = {name: record(raw) for name, raw in selected.items()}
    producer = {key: os.environ.get(key) for key in (
        "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA",
        "GITHUB_WORKFLOW_SHA", "GITHUB_WORKFLOW_REF", "GITHUB_REF", "GITHUB_EVENT_NAME")}
    receipt = {
        "schema": "continuation-class-constancy-review-blob-receipt-577a/v2",
        "status": "accepted-and-unreferenced-blobs-created",
        "source_commit": request["source_commit"], "integration_base": request["integration_base"],
        "proof_run_id": run_id, "proof_run_attempt": attempt, "artifact_id": artifact_id,
        "receiver_source_commit": receiver_source, "receiver_producer": producer,
        "control_files": controls, "request": request, "independent_acceptance": accepted,
        "lossless_audit_storage": gzip_storage,
        "total_blob_bytes": sum(map(len, selected.values())), "files": {
            name: {**row, "returned_git_blob_sha1": row["git_blob_sha1"]}
            for name, row in files.items()},
        "remote_operations": {"git_blobs_created": len(files), "trees_created": 0,
                              "commits_created": 0, "refs_changed": 0,
                              "pull_requests_created": 0, "status_updates": 0},
        "limits": {"original_zip_bytes": request["maximum_original_zip_bytes"],
                   "per_blob_bytes": MAX_BLOB_BYTES, "total_blob_bytes": MAX_TOTAL_BLOB_BYTES},
        "acceptance_scope": "Exact original source/run, ten fresh roots, nine origins and original mathematical contract; no whole-project or newer-integration build is asserted.",
    }
    require(len(encoded(receipt)) <= MAX_RECEIPT_BYTES,
            "Independent acceptance is retained locally, but its complete receipt exceeds the compact bound")
    (directory / "producer-manifest.json").write_bytes(manifest_raw)
    (directory / "publication-inventory.json").write_bytes(encoded(files))
    published = {}
    (directory / "publication-progress.json").write_bytes(encoded(published))
    # This is the only remote mutation: content-addressed unreferenced blobs.
    # Complete checker acceptance and every storage gate have already passed.
    for index, name in enumerate(sorted(BLOB_FILES)):
        body = json.dumps({"content": base64.b64encode(selected[name]).decode("ascii"),
                           "encoding": "base64"}).encode()
        raw = subprocess.check_output(
            ["gh", "api", "--method", "POST", f"repos/{REPOSITORY}/git/blobs", "--input", "-"],
            cwd=repo, input=body)
        response = js(raw)
        (directory / f"blob-response-{index}.json").write_bytes(raw)
        require(response.get("sha") == files[name]["git_blob_sha1"],
                "GitHub returned a different content-addressed blob identity")
        published[name] = {**files[name], "returned_git_blob_sha1": response["sha"]}
        (directory / "publication-progress.json").write_bytes(encoded(published))
    require(set(published) == BLOB_FILES and published == receipt["files"],
            "Durable blob publication is incomplete")
    final = encoded(receipt)
    (directory / "receipt.json").write_bytes(final)
    print("CONTINUATION_CLASS_REVIEW_BLOBS_577A " + json.dumps(receipt, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
