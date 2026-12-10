#!/usr/bin/env python3
"""Authenticate the D032 hosted packet and create only unreferenced Git blobs.

This transport runs no Lean compiler and mutates no tree, commit, ref, pull
request, blueprint or acceptance status. The independently pinned checker must
verify the complete provider packet before any evidence blob is published.
The producer is a PR integration: its checked source is distinct from run.head_sha.
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/paper-frontier-20261209-d032"
WORKFLOW = ".github/workflows/native-interior-hosted-review-d032.yml"
HELPER = "tools/lean/native_interior_hosted_receive_d032.py"
REQUEST = "ci/lean/native-interior-hosted-review-d032.json"
CHECKER = "tools/lean/native_interior_hosted_review_d032.py"
CHECKER_SHA256 = "854926a14f6b19f3de366e3bb27b51a4b60ab620ba6636eb9c6505d0d4579ca9"
PROOF_HEAD = "e0c40ba3bd9495f53750c074550e77c5d20307a0"
PROOF_RUN = 48373133683
PROOF_ATTEMPT = 1
PROOF_WORKFLOW = ".github/workflows/native-interior-scoped-check-d032.yml"
BASELINE_RUN = 48169698680
BASELINE_ARTIFACT = 16223281123
MAX_ZIP_BYTES = 136 * 1024**2
MAX_MEMBER_BYTES = 128 * 1024**2
MAX_JSON_BYTES = 8 * 1024**2
MAX_BLOB_BYTES = 8 * 1024**2
MAX_TOTAL_BLOB_BYTES = 512 * 1024**2
MAX_RECEIPT_BYTES = 1024**2
MAX_BLOB_PARTS = 128
READABLE_REQUIRED = frozenset((
    "audit-public-types.json", "audit-contract-bodies.json", "audit-origins.json",
    "audit-declarations.jsonl", "audit.log.gz", "source-snapshot.json",
    "receipt-summary.json", "plan.json", "summary.json", "strict-results.json",
    "strict-inherited.json.gz", "incremental.log.gz", "fresh-driver.log.gz",
))
READABLE_OPTIONAL = frozenset(("donor-receipt.json",))
AUTHORITY_FILES = (
    "official-run.json", "official-artifacts.json", "official-artifact.json",
    "baseline-official-run.json", "baseline-official-artifact.json",
    "checker-command.json",
)


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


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


def digest(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()


def git(repo, *arguments):
    return subprocess.check_output(["git", *arguments], cwd=repo)


def plain_file(path):
    require(not path.is_symlink() and path.is_file(), "Expected a regular local file: " + str(path))
    require(stat.S_ISREG(path.stat().st_mode), "Nonregular local file: " + str(path))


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
    for path in (HELPER, WORKFLOW, REQUEST, CHECKER):
        local = repo / path
        plain_file(local)
        raw = local.read_bytes()
        require(raw == git(repo, "show", source + ":" + path),
                "Receiver control differs from its exact Git source: " + path)
        controls[path] = record(raw)
    require(controls[CHECKER]["sha256"] == CHECKER_SHA256,
            "Independent checker source changed")
    return source, controls


def request_guard(repo):
    request = js((repo / REQUEST).read_bytes())
    expected = {
        "schema": "native-interior-hosted-review-request-d032/v1",
        "proof_head": PROOF_HEAD, "run_id": PROOF_RUN, "run_attempt": PROOF_ATTEMPT,
        "checker_sha256": CHECKER_SHA256, "maximum_original_zip_bytes": MAX_ZIP_BYTES,
        "maximum_blob_bytes": MAX_BLOB_BYTES, "maximum_total_blob_bytes": MAX_TOTAL_BLOB_BYTES,
    }
    require(request == expected, "Review request differs from the exact independently reviewed scope")
    return request


def capture(repo, argv, path, limit):
    """Stream bounded command output to a new file without retaining it in RAM."""
    require(not path.exists(), "Refusing an existing output: " + str(path))
    process = subprocess.Popen(argv, cwd=repo, stdout=subprocess.PIPE)
    assert process.stdout is not None
    size = 0
    try:
        with path.open("xb") as target, process.stdout:
            while True:
                block = process.stdout.read(min(1024**2, limit - size + 1))
                if not block:
                    break
                size += len(block)
                require(size <= limit, "Command output exceeds its explicit byte budget")
                target.write(block)
        require(process.wait() == 0, "Command failed: " + argv[0])
    except BaseException:
        process.kill()
        process.wait()
        raise
    return size


def api(repo, directory, endpoint, filename):
    target = directory / filename
    capture(repo, ["gh", "api", "--method", "GET", endpoint], target, MAX_JSON_BYTES)
    return js(target.read_bytes())


def fetch_checked_integration(repo, archive, run):
    """Read only the provider-authenticated bounded manifest before invoking the checker."""
    with zipfile.ZipFile(archive) as zipped:
        entries = zipped.infolist()
        require(len(entries) == 3 and {item.filename for item in entries}
                == {"manifest.json", "evidence.tar.gz", "evidence.sha256"},
                "Unexpected original ZIP member inventory")
        for item in entries:
            require(not item.is_dir() and not item.flag_bits & 1
                    and stat.S_IFMT(item.external_attr >> 16) in (0, stat.S_IFREG),
                    "Nonregular, directory or encrypted original ZIP member")
        require(zipped.getinfo("manifest.json").file_size <= MAX_JSON_BYTES,
                "Manifest exceeds its explicit budget")
        require(zipped.getinfo("evidence.sha256").file_size <= 256
                and zipped.getinfo("evidence.tar.gz").file_size <= MAX_MEMBER_BYTES,
                "Original ZIP member exceeds its explicit budget")
        raw = zipped.read("manifest.json")
    manifest = js(raw)
    require(manifest.get("schema") == "native-interior-scoped-check-evidence-d032/v1",
            "Wrong original manifest schema")
    source = manifest.get("source_commit")
    require(isinstance(source, str) and re.fullmatch(r"[0-9a-f]{40}", source),
            "Invalid checked integration commit")
    producer = manifest.get("producer", {})
    expected = {
        "GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(PROOF_RUN),
        "GITHUB_RUN_ATTEMPT": str(PROOF_ATTEMPT), "GITHUB_EVENT_NAME": "pull_request",
        "GITHUB_SHA": source, "PR_HEAD_SHA": PROOF_HEAD, "PR_NUMBER": "160",
        "PR_HEAD_REF": BRANCH,
    }
    require(all(producer.get(key) == value for key, value in expected.items()),
            "Original manifest is not this exact PR producer")
    require(run["head_sha"] == PROOF_HEAD and source != PROOF_HEAD,
            "PR integration source was conflated with the proof head")
    present = subprocess.run(
        ["git", "cat-file", "-e", source + "^{commit}"], cwd=repo,
        stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
    ).returncode == 0
    if not present:
        # Validated SHA only; this writes objects, not a local ref or checkout.
        git(repo, "fetch", "--no-tags", "--no-write-fetch-head", "origin", source)
    parents = git(repo, "rev-list", "--parents", "-n", "1", source).decode().split()
    require(len(parents) == 3 and parents[0] == source and parents[2] == PROOF_HEAD,
            "Original checked source is not the exact two-parent PR integration")
    require(producer.get("CHECKED_BASE_SHA") == parents[1],
            "Manifest integration base differs from its actual first parent")
    return raw, source, parents[1]


def publication_plan(selected):
    """Seal whole-file and ordered part hashes before the first remote POST."""
    files, total, parts = {}, 0, 0
    for name in sorted(selected):
        path = selected[name]
        plain_file(path)
        size = path.stat().st_size
        require(size <= MAX_TOTAL_BLOB_BYTES, "Selected file exceeds the total storage bound")
        total += size
        whole = hashlib.sha256()
        rows = []
        offset = 0
        with path.open("rb") as source:
            while True:
                raw = source.read(MAX_BLOB_BYTES)
                if not raw:
                    if not rows:
                        rows.append({"index": 0, "offset": 0, **record(b"")})
                    break
                whole.update(raw)
                rows.append({"index": len(rows), "offset": offset, **record(raw)})
                offset += len(raw)
        require(offset == size, "Selected file changed while sealing: " + name)
        files[name] = {"bytes": size, "sha256": whole.hexdigest(),
                       "encoding": "ordered-binary-parts", "parts": rows}
        parts += len(rows)
    require(total <= MAX_TOTAL_BLOB_BYTES and parts <= MAX_BLOB_PARTS,
            "Complete selected evidence exceeds its explicit storage budget")
    return files, total, parts


def publish(repo, directory, selected, files):
    published = {}
    progress = directory / "publication-progress.json"
    progress.write_bytes(encoded(published))
    for name in sorted(files):
        path = selected[name]
        row = files[name]
        require(path.stat().st_size == row["bytes"] and digest(path) == row["sha256"],
                "Selected file changed before publication: " + name)
        completed = []
        with path.open("rb") as source:
            for part in row["parts"]:
                raw = source.read(part["bytes"])
                require(record(raw) == {key: part[key] for key in ("bytes", "sha256", "git_blob_sha1")},
                        "Part changed before publication: " + name)
                body = json.dumps({"content": base64.b64encode(raw).decode("ascii"),
                                   "encoding": "base64"}).encode()
                response = js(subprocess.check_output(
                    ["gh", "api", "--method", "POST", f"repos/{REPOSITORY}/git/blobs", "--input", "-"],
                    cwd=repo, input=body,
                ))
                require(response.get("sha") == part["git_blob_sha1"],
                        "GitHub returned a different content-addressed blob identity")
                completed.append({**part, "returned_git_blob_sha1": response["sha"]})
                published[name] = {**row, "parts": completed}
                progress.write_bytes(encoded(published))
            require(not source.read(1), "Selected file grew while publishing: " + name)
    require(all(published[name]["parts"] == [
        {**part, "returned_git_blob_sha1": part["git_blob_sha1"]} for part in row["parts"]
    ] for name, row in files.items()), "Unreferenced blob publication is incomplete")
    return published


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.parse_args()
    repo = Path.cwd().resolve()
    receiver_source, controls = consumer_guard(repo)
    request = request_guard(repo)
    directory = repo / ".native-interior-hosted-review-d032"
    directory.mkdir(exist_ok=False)

    run = api(repo, directory,
              f"repos/{REPOSITORY}/actions/runs/{PROOF_RUN}/attempts/{PROOF_ATTEMPT}",
              "official-run.json")
    expected_run = {
        "id": PROOF_RUN, "run_attempt": PROOF_ATTEMPT, "head_sha": PROOF_HEAD,
        "head_branch": BRANCH, "event": "pull_request", "path": PROOF_WORKFLOW,
    }
    require(all(run.get(key) == value for key, value in expected_run.items())
            and all(run.get(key, {}).get("full_name") == REPOSITORY
                    for key in ("repository", "head_repository")),
            "Requested provider run identity differs")
    if run.get("status") != "completed" or run.get("conclusion") != "success":
        availability = {
            "schema": "native-interior-hosted-review-availability-d032/v1",
            "status": "producer-not-ready-or-not-successful", "run_id": PROOF_RUN,
            "run_attempt": PROOF_ATTEMPT, "producer_status": run.get("status"),
            "producer_conclusion": run.get("conclusion"), "evidence_verified": False,
            "git_blobs_created": 0,
        }
        (directory / "availability.json").write_bytes(encoded(availability))
        raise SystemExit("Exact producer has not completed successfully; no evidence or acceptance claimed.")
    listing = api(repo, directory, f"repos/{REPOSITORY}/actions/runs/{PROOF_RUN}/artifacts?per_page=100",
                  "official-artifacts.json")
    require(listing["total_count"] == len(listing["artifacts"]),
            "Incomplete official artifact listing")
    expected_name = f"native-interior-scoped-check-d032-{PROOF_RUN}-{PROOF_ATTEMPT}"
    matches = [row for row in listing["artifacts"] if row["name"] == expected_name]
    require(len(matches) == 1, "Exact proof artifact is missing or ambiguous; no evidence claimed")
    artifact_id = matches[0]["id"]
    require(type(artifact_id) is int and artifact_id > 0, "Invalid artifact identity")
    artifact = api(repo, directory, f"repos/{REPOSITORY}/actions/artifacts/{artifact_id}",
                   "official-artifact.json")
    require(artifact == matches[0], "Official artifact changed between listing and lookup")
    require(artifact.get("expired") is False
            and type(artifact.get("size_in_bytes")) is int
            and 0 < artifact["size_in_bytes"] <= MAX_ZIP_BYTES
            and isinstance(artifact.get("digest"), str)
            and re.fullmatch(r"sha256:[0-9a-f]{64}", artifact["digest"]),
            "Original artifact identity, digest or storage bound differs")
    require(artifact.get("workflow_run", {}).get("id") == PROOF_RUN
            and artifact["workflow_run"].get("head_sha") == PROOF_HEAD,
            "Original artifact belongs to a different producer")
    api(repo, directory, f"repos/{REPOSITORY}/actions/runs/{BASELINE_RUN}/attempts/1",
        "baseline-official-run.json")
    api(repo, directory, f"repos/{REPOSITORY}/actions/artifacts/{BASELINE_ARTIFACT}",
        "baseline-official-artifact.json")
    archive = directory / "original-artifact.zip"
    capture(repo, ["gh", "api", "--method", "GET",
                   f"repos/{REPOSITORY}/actions/artifacts/{artifact_id}/zip"], archive, MAX_ZIP_BYTES)
    require(archive.stat().st_size == artifact["size_in_bytes"]
            and "sha256:" + digest(archive) == artifact["digest"],
            "Downloaded ZIP differs from exact provider bytes")
    manifest_raw, source_commit, integration_base = fetch_checked_integration(repo, archive, run)
    (directory / "producer-manifest.json").write_bytes(manifest_raw)

    report = directory / "evidence-review.json"
    readable = directory / "readable"
    argv = [
        sys.executable, str(repo / CHECKER), "--repo", str(repo), "--artifact", str(archive),
        "--run-json", str(directory / "official-run.json"),
        "--artifact-json", str(directory / "official-artifact.json"),
        "--proof-head", PROOF_HEAD, "--run-id", str(PROOF_RUN), "--attempt", str(PROOF_ATTEMPT),
        "--output", str(report), "--readable", str(readable),
        "--baseline-run-json", str(directory / "baseline-official-run.json"),
        "--baseline-artifact-json", str(directory / "baseline-official-artifact.json"),
    ]
    (directory / "checker-command.json").write_bytes(encoded({"argv": argv}))
    subprocess.run(argv, cwd=repo, check=True)
    plain_file(report)
    require(report.stat().st_size <= MAX_JSON_BYTES, "Checker report exceeds its explicit budget")
    checked = js(report.read_bytes())
    require(checked.get("schema") == "native-interior-scoped-evidence-verification-d032/v1"
            and checked.get("status") == "evidence-verified-review-required"
            and checked.get("proof_head") == PROOF_HEAD
            and checked.get("source_commit") == source_commit
            and checked.get("integration_base") == integration_base
            and checked.get("independent_checker_sha256") == CHECKER_SHA256
            and checked.get("official_run", {}).get("id") == PROOF_RUN
            and checked["official_run"].get("attempt") == PROOF_ATTEMPT
            and checked["official_run"].get("metadata_sha256") == digest(directory / "official-run.json")
            and checked.get("artifact", {}).get("id") == artifact_id
            and checked["artifact"].get("zip_sha256") == digest(archive)
            and checked["artifact"].get("metadata_sha256") == digest(directory / "official-artifact.json"),
            "Pinned checker did not verify this exact source, producer and original artifact")
    names = set(checked.get("readable_files", {}))
    require(READABLE_REQUIRED <= names <= READABLE_REQUIRED | READABLE_OPTIONAL,
            "Checker readable selection differs from the exact reviewed inventory")
    require(readable.is_dir() and not readable.is_symlink()
            and {path.name for path in readable.iterdir()} == names,
            "Checker readable directory contains missing or unexpected entries")
    selected = {
        "original-artifact.zip": archive, "evidence-review.json": report,
        "producer-manifest.json": directory / "producer-manifest.json",
        **{name: directory / name for name in AUTHORITY_FILES},
    }
    for name in sorted(names):
        require(PurePosixPath(name).name == name, "Readable name is not a plain filename")
        path = readable / name
        plain_file(path)
        row = checked["readable_files"][name]
        require(type(row.get("bytes")) is int and 0 <= row["bytes"] <= MAX_TOTAL_BLOB_BYTES
                and row["bytes"] == path.stat().st_size and row.get("sha256") == digest(path),
                "Selected readable file differs from the checker: " + name)
        selected["readable/" + name] = path

    files, total, parts = publication_plan(selected)
    require(consumer_guard(repo) == (receiver_source, controls) and request_guard(repo) == request,
            "Receiver controls changed before durable publication")
    producer = {key: os.environ.get(key) for key in (
        "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA",
        "GITHUB_WORKFLOW_SHA", "GITHUB_WORKFLOW_REF", "GITHUB_REF", "GITHUB_EVENT_NAME")}
    receipt = {
        "schema": "native-interior-hosted-review-blob-receipt-d032/v1",
        "status": "evidence-verified-review-required-and-unreferenced-blobs-created",
        "proof_head": PROOF_HEAD, "source_commit": source_commit, "integration_base": integration_base,
        "proof_run_id": PROOF_RUN, "proof_run_attempt": PROOF_ATTEMPT, "artifact_id": artifact_id,
        "receiver_source_commit": receiver_source, "receiver_producer": producer,
        "control_files": controls, "request": request,
        "independent_review_report": record(report.read_bytes()),
        "gzip_storage": checked["gzip_storage"],
        "total_blob_bytes": total, "blob_parts": parts, "files": files,
        "remote_operations": {"git_blobs_created": parts, "trees_created": 0,
                              "commits_created": 0, "refs_changed": 0,
                              "pull_requests_created": 0, "status_updates": 0},
        "limits": {"original_zip_bytes": MAX_ZIP_BYTES, "per_blob_bytes": MAX_BLOB_BYTES,
                   "total_blob_bytes": MAX_TOTAL_BLOB_BYTES, "blob_parts": MAX_BLOB_PARTS},
        "scope": "Transported and independently byte-verified nineteen-root compiler evidence only; original-contract and mathematical acceptance remain open.",
    }
    require(len(encoded(receipt)) <= MAX_RECEIPT_BYTES,
            "Complete publication receipt exceeds its compact budget")
    (directory / "publication-inventory.json").write_bytes(encoded(files))
    published = publish(repo, directory, selected, files)
    receipt["files"] = published
    final = encoded(receipt)
    require(len(final) <= MAX_RECEIPT_BYTES, "Completed receipt exceeds its compact budget")
    (directory / "receipt.json").write_bytes(final)
    print("NATIVE_INTERIOR_REVIEW_BLOBS_D032 " + json.dumps(receipt, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
