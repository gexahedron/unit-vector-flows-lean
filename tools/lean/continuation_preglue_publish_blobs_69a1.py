#!/usr/bin/env python3
"""Publish exactly the reviewed metadata/render outputs as unreferenced Git blobs."""
from __future__ import annotations

import base64
import hashlib
import json
import os
from pathlib import Path
import re
import stat
import subprocess

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/continuation-preglue-publication-69a1-v3"
WORKFLOW = ".github/workflows/continuation-preglue-publication-69a1.yml"
CONTROLLER = "tools/lean/continuation_preglue_publish_metadata_69a1.py"
SPEC = "ci/lean/continuation-preglue-publication-69a1.json"
EXPORTER = "tools/lean/continuation_preglue_publish_blobs_69a1.py"
ACTION = "continuation-maps--breaking-preglue-closeness"
SCHEMA = "continuation-preglue-metadata-publication-69a1/v1"
OUTPUTS = (
    "README.md",
    "blueprint/README.md",
    "blueprint/coordination.md",
    "blueprint/milestones.json",
    "blueprint/atomic/catalogue.json",
    "blueprint/evidence/complete-source-audit.json",
    "docs/validation/continuation-preglue-closeness-69a1/README.md",
    "blueprint/evidence/continuation-preglue-closeness-69a1/acceptance.json",
    "blueprint/index.html",
    "blueprint/dependency_graph.svg",
    "blueprint/archived.html",
    "blueprint/bundled.html",
    "blueprint/evidence/continuation-preglue-closeness-69a1/publication-verification.json",
)
MAX_FILE, MAX_TOTAL, MAX_MANIFEST = 16 * 1024**2, 64 * 1024**2, 256 * 1024
PRODUCER_KEYS = (
    "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_EVENT_NAME",
    "GITHUB_REF", "GITHUB_SHA", "GITHUB_WORKFLOW_SHA", "GITHUB_WORKFLOW_REF",
)
HASH = re.compile(r"[0-9a-f]{64}")
COMMIT = re.compile(r"[0-9a-f]{40}")


def require(value, message):
    if not value:
        raise ValueError(message)


def unique_keys(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def invalid_constant(value):
    raise ValueError("Non-finite JSON value")


def parse(raw):
    return json.loads(raw, object_pairs_hook=unique_keys, parse_constant=invalid_constant)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def record(raw):
    return {"bytes": len(raw), "sha256": sha(raw),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def encoded(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()


def git(repo, *arguments):
    return subprocess.check_output(["git", *arguments], cwd=repo)


def regular(repo, path):
    require(path.is_relative_to(repo), "File is outside the source checkout")
    current = repo
    for part in path.relative_to(repo).parts:
        current = current / part
        require(not current.is_symlink(), "Symbolic link in publication path")
    require(stat.S_ISREG(path.stat().st_mode), "Publication member is not a regular file")
    return path


def source_guard(repo):
    source = git(repo, "rev-parse", "HEAD").decode().strip()
    require(COMMIT.fullmatch(source), "Invalid source commit")
    expected = {
        "GITHUB_ACTIONS": "true", "GITHUB_REPOSITORY": REPOSITORY,
        "GITHUB_EVENT_NAME": "push", "GITHUB_REF": "refs/heads/" + BRANCH,
        "GITHUB_SHA": source, "GITHUB_WORKFLOW_SHA": source,
        "GITHUB_WORKFLOW_REF": REPOSITORY + "/" + WORKFLOW + "@refs/heads/" + BRANCH,
    }
    require(all(os.environ.get(k) == v for k, v in expected.items()),
            "Unexpected publication producer")
    for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"):
        require(re.fullmatch(r"[1-9][0-9]*", os.environ.get(key, "")), "Invalid run/attempt")
    for path in (WORKFLOW, CONTROLLER, SPEC, EXPORTER):
        require(regular(repo, repo / path).read_bytes() == git(repo, "show", "HEAD:" + path),
                "A publication control differs from its source commit")
    pins = (
        (CONTROLLER, "METADATA_CONTROLLER_SHA256"),
        (SPEC, "PUBLICATION_SPEC_SHA256"),
        (EXPORTER, "PUBLICATION_EXPORTER_SHA256"),
    )
    for path, key in pins:
        expected_hash = os.environ.get(key, "")
        require(HASH.fullmatch(expected_hash) and expected_hash != "0" * 64
                and sha((repo / path).read_bytes()) == expected_hash,
                "Unreviewed or inactive publication source pin")
    subprocess.run(["git", "diff", "--cached", "--quiet", "HEAD"], cwd=repo, check=True)
    changed = set(git(repo, "diff", "--name-only", "-z", "HEAD").decode().split("\0")) - {""}
    require(changed <= set(OUTPUTS), "A tracked non-output source changed")
    return source, {key: os.environ[key] for key in PRODUCER_KEYS}


def main():
    repo = Path.cwd().resolve()
    source, producer = source_guard(repo)
    packet = repo / ".preglue-publish-69a1"
    manifest_path = regular(repo, packet / "manifest.json")
    require(manifest_path.stat().st_size <= MAX_MANIFEST, "Manifest exceeds the reviewed bound")
    manifest_bytes = manifest_path.read_bytes()
    manifest = parse(manifest_bytes)
    require(manifest["schema"] == SCHEMA and manifest["status"] == "rendered"
            and manifest["action"] == ACTION and manifest["source_commit"] == source,
            "Manifest is not the exact successful source-bound publication")
    require(isinstance(manifest["producer"], dict)
            and all(manifest["producer"].get(k) == v for k, v in producer.items()),
            "Manifest producer differs")
    require(isinstance(manifest["files"], dict) and set(manifest["files"]) == set(OUTPUTS)
            and len(OUTPUTS) == 13, "Publication file allowlist differs")
    generated = packet / "generated"
    actual_paths = set()
    require(generated.is_dir() and not generated.is_symlink(), "Missing regular generated directory")
    for path in generated.rglob("*"):
        require(not path.is_symlink(), "Symbolic link in generated packet")
        if path.is_file():
            regular(repo, path)
            actual_paths.add(path.relative_to(generated).as_posix())
        else:
            require(path.is_dir(), "Unexpected nonregular generated member")
    require(actual_paths == set(OUTPUTS), "Generated packet membership differs")
    prepared, records = {}, {}
    claimed_total = 0
    for name in OUTPUTS:
        expected = manifest["files"][name]
        require(isinstance(expected, dict) and set(expected) == {"bytes", "sha256", "git_blob_sha1"}
                and type(expected["bytes"]) is int and 0 < expected["bytes"] <= MAX_FILE
                and isinstance(expected["sha256"], str) and HASH.fullmatch(expected["sha256"])
                and isinstance(expected["git_blob_sha1"], str) and COMMIT.fullmatch(expected["git_blob_sha1"]),
                "Malformed publication file record")
        claimed_total += expected["bytes"]
        require(claimed_total <= MAX_TOTAL, "Publication exceeds aggregate bound")
        path = regular(repo, generated / name)
        require(path.stat().st_size == expected["bytes"], "Generated file size differs")
        raw = path.read_bytes()
        require(record(raw) == expected, "Generated file identity differs")
        current = regular(repo, repo / name)
        require(current.stat().st_size == len(raw) and record(current.read_bytes()) == expected,
                "Packet output differs from the rendered checkout file")
        prepared[name], records[name] = raw, expected
    require(sum(len(raw) for raw in prepared.values()) <= MAX_TOTAL, "Publication exceeds aggregate bound")
    require(source_guard(repo) == (source, producer), "Source moved during preflight")
    require(manifest_path.read_bytes() == manifest_bytes, "Manifest moved during preflight")
    validation = {
        "schema": "continuation-preglue-metadata-blob-publication-69a1/v1",
        "status": "validated-before-publication", "source_commit": source,
        "producer": producer, "manifest_sha256": sha(manifest_bytes), "manifest": manifest,
        "controller_sha256": sha((repo / CONTROLLER).read_bytes()),
        "spec_sha256": sha((repo / SPEC).read_bytes()),
        "exporter_sha256": sha((repo / EXPORTER).read_bytes()),
        "workflow_sha256": sha((repo / WORKFLOW).read_bytes()),
        "files": records, "total_bytes": sum(row["bytes"] for row in records.values()),
    }
    (packet / "export-validation.json").write_bytes(encoded(validation))
    require(bool(os.environ.get("GH_TOKEN")), "Missing normal Actions token")
    published = {}
    (packet / "export-progress.json").write_bytes(encoded(published))
    # Every file and source guard above is checked before the first remote mutation.
    # The only remote operations are POSTs to this fixed repository's Git blob API.
    for name in OUTPUTS:
        body = json.dumps({"content": base64.b64encode(prepared[name]).decode("ascii"),
                           "encoding": "base64"}).encode()
        response = subprocess.run(
            ["gh", "api", "--method", "POST", f"repos/{REPOSITORY}/git/blobs", "--input", "-"],
            cwd=repo, input=body, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
        require(response.returncode == 0, "GitHub blob POST failed")
        require(len(response.stdout) <= 64 * 1024, "Unexpected GitHub blob response size")
        returned = parse(response.stdout)
        require(returned.get("sha") == records[name]["git_blob_sha1"],
                "GitHub returned a different content-addressed blob")
        published[name] = {**records[name], "returned_git_blob_sha1": returned["sha"]}
        (packet / "export-progress.json").write_bytes(encoded(published))
    require(source_guard(repo) == (source, producer), "Source moved during publication")
    require(len(published) == 13, "Incomplete immutable publication")
    receipt = {
        **validation, "status": "validated-and-unreferenced-blobs-created", "files": published,
        "remote_operations": {"git_blobs_created": 13, "trees_created": 0,
                              "commits_created": 0, "refs_changed": 0},
        "acceptance": "metadata-and-render-transport-only-no-new-mathematical-acceptance",
    }
    final = encoded(receipt)
    require(len(final) <= 128 * 1024, "Publication receipt exceeds the console bound")
    (packet / "blob-receipt.json").write_bytes(final)
    print("CONTINUATION_PREGLUE_PUBLICATION_BLOBS_69A1 " +
          json.dumps(receipt, sort_keys=True, separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()
