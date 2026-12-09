#!/usr/bin/env python3
"""Validate one frozen render artifact and publish only unreferenced Git blobs.

The successful original normal builder remains authoritative for rendering.
This receiver independently validates provider bytes, every frozen source blob,
the complete seven-file packet and its receipts. It never creates a tree,
commit, reference, pull request, or mathematical-status update.
"""
from __future__ import annotations

import base64
import hashlib
import json
import math
import os
from pathlib import Path, PurePosixPath
import stat
import subprocess
import zipfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/continuation-class-local-constancy-20261209-577a"
WORKFLOW = ".github/workflows/continuation-class-render-receive-577a.yml"
HELPER = "blueprint/evidence/continuation-class-constancy-577a/receive_render.py"
SOURCE = "f0908a25dc2683f206074fc7c2abaa1c00cbc73b"
RUN_ID, ATTEMPT = 48249220286, 1
ARTIFACT_ID = 16256629939
ARTIFACT_NAME = "continuation-blueprint-577a-48249220286-1"
ZIP_BYTES = 2454151
ZIP_SHA256 = "6c24d3ed34bc49966ef597b661afcdbe5119ec483da72cbec54970d59730bc81"
SOURCE_WORKFLOW = ".github/workflows/continuation-class-blueprint-577a.yml"
SOURCE_HELPER = "blueprint/evidence/continuation-class-constancy-577a/render_blueprint.py"
SOURCE_PINS = {
    SOURCE_HELPER: ("67b20f118b4a5f1e9820eea4e552a3a4831aee16",
                    "0350dce18969fc8fa13af3ec9a29ab2b99daddf97bb794212245ebd2d57a5f5b"),
    SOURCE_WORKFLOW: ("3b1e95f7ce32d756b46445204bfa7b5fe284680d",
                      "c918eb8aad0135e4cddea0290941641f4a5a94962ecc30861c3171904ad9c136"),
    "blueprint/build.py": ("ab5c36853cf263b5d3e3b8d00fbec0909bb3b6f7",
                          "fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3"),
}
TREE_FILES = 16057
TREE_SHA256 = "6e9fb258c6b08aab789eaff208e50d0ec25af97cf03c1f13d707314b770d3655"
OUTPUTS = ("blueprint/index.html", "blueprint/dependency_graph.svg",
           "blueprint/archived.html", "blueprint/bundled.html")
PACKET_NAMES = {"manifest.json", "source-inputs.json", "command.log"} | {
    "generated/" + name for name in OUTPUTS}
SCHEMA = "continuation-class-blueprint-render-577a/v1"
REPORT_SCHEMA = "continuation-class-blueprint-blob-receipt-577a/v1"
MAX_FILE_BYTES, MAX_PACKET_BYTES = 16 * 1024**2, 24 * 1024**2


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def encoded(value):
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()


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


def record(raw, mode="100644"):
    return {"bytes": len(raw), "sha256": sha(raw), "mode": mode,
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def checked_record(row, expected, label):
    require(isinstance(row, dict) and set(row) == {"bytes", "sha256", "mode", "git_blob_sha1"}
            and type(row["bytes"]) is int and row["bytes"] >= 0
            and row == expected, "File identity mismatch: " + label)


def git(repo, *arguments):
    return subprocess.check_output(["git", *arguments], cwd=repo)


def consumer_guard(repo):
    source = git(repo, "rev-parse", "HEAD").decode().strip()
    expected = {
        "GITHUB_ACTIONS": "true", "GITHUB_REPOSITORY": REPOSITORY,
        "GITHUB_EVENT_NAME": "push", "GITHUB_REF": "refs/heads/" + BRANCH,
        "GITHUB_SHA": source, "GITHUB_WORKFLOW_SHA": source,
        "GITHUB_WORKFLOW_REF": REPOSITORY + "/" + WORKFLOW + "@refs/heads/" + BRANCH,
    }
    require(all(os.environ.get(k) == v for k, v in expected.items()),
            "Receiver is not the exact authorized own-branch workflow source")
    subprocess.run(["git", "diff", "--quiet", "HEAD", "--", HELPER, WORKFLOW], cwd=repo, check=True)
    return source


def frozen_sources(repo):
    """Bind metadata to the independent API inventory, then hash actual Git bytes."""
    tree = {}
    raw = git(repo, "ls-tree", "-r", "-l", "-z", "--full-tree", SOURCE)
    for row in raw.split(b"\0"):
        if not row:
            continue
        header, raw_path = row.split(b"\t", 1)
        mode, kind, oid, length = header.decode("ascii").split()
        path = raw_path.decode("ascii")
        parts = PurePosixPath(path)
        require(kind == "blob" and mode in {"100644", "100755"}
                and not parts.is_absolute() and ".." not in parts.parts
                and all(32 <= ord(c) < 127 for c in path) and path not in tree,
                "Unexpected frozen tree entry")
        tree[path] = {"mode": mode, "git_blob_sha1": oid, "bytes": int(length)}
    descriptor = "".join(path + "\0" + row["mode"] + "\0" + row["git_blob_sha1"]
                         + "\0" + str(row["bytes"]) + "\n"
                         for path, row in sorted(tree.items())).encode("ascii")
    require(len(tree) == TREE_FILES and sha(descriptor) == TREE_SHA256,
            "Frozen source tree differs from the independently fetched complete API inventory")
    sizes = {}
    for row in tree.values():
        oid = row["git_blob_sha1"]
        require(oid not in sizes or sizes[oid] == row["bytes"], "Inconsistent shared Git blob size")
        sizes[oid] = row["bytes"]
    hashes = {}
    process = subprocess.Popen(["git", "cat-file", "--batch"], cwd=repo,
                               stdin=subprocess.PIPE, stdout=subprocess.PIPE)
    try:
        for oid, size in sorted(sizes.items()):
            process.stdin.write((oid + "\n").encode("ascii"))
            process.stdin.flush()
            header = process.stdout.readline().decode("ascii").strip().split()
            require(header == [oid, "blob", str(size)], "Unexpected frozen Git blob header")
            h, blob = hashlib.sha256(), hashlib.sha1(b"blob " + str(size).encode() + b"\0")
            remaining = size
            while remaining:
                block = process.stdout.read(min(1024 * 1024, remaining))
                require(bool(block), "Truncated frozen Git blob")
                h.update(block)
                blob.update(block)
                remaining -= len(block)
            require(process.stdout.read(1) == b"\n" and blob.hexdigest() == oid,
                    "Frozen Git blob content does not match its object identity")
            hashes[oid] = h.hexdigest()
        process.stdin.close()
        require(process.wait() == 0, "Frozen Git blob reader failed")
    except BaseException:
        process.kill()
        process.wait()
        raise
    finally:
        process.stdout.close()
    for path, row in tree.items():
        row["sha256"] = hashes[row["git_blob_sha1"]]
    for path, (oid, digest) in SOURCE_PINS.items():
        require(tree[path]["git_blob_sha1"] == oid and tree[path]["sha256"] == digest,
                "Original reviewed renderer or unchanged builder source differs")
    return tree


def unpack(archive):
    require(archive.stat().st_size == ZIP_BYTES and sha(archive.read_bytes()) == ZIP_SHA256,
            "Original artifact ZIP differs from its fixed provider size/checksum")
    with zipfile.ZipFile(archive) as z:
        members = z.infolist()
        require(len(members) == 7 and {m.filename for m in members} == PACKET_NAMES,
                "Render ZIP must contain exactly the original seven files")
        require(sum(m.file_size for m in members) <= MAX_PACKET_BYTES,
                "Render packet exceeds its uncompressed bound")
        for member in members:
            mode = member.external_attr >> 16
            require(not member.is_dir() and not member.flag_bits & 1
                    and stat.S_IFMT(mode) in (0, stat.S_IFREG)
                    and 0 <= member.file_size <= MAX_FILE_BYTES,
                    "Nonregular, encrypted, or oversized render ZIP member")
        return {name: z.read(name) for name in sorted(PACKET_NAMES)}


def validate_packet(data, tree):
    manifest, inventory = js(data["manifest.json"]), js(data["source-inputs.json"])
    producer = {
        "GITHUB_REPOSITORY": REPOSITORY, "GITHUB_RUN_ID": str(RUN_ID),
        "GITHUB_RUN_ATTEMPT": str(ATTEMPT), "GITHUB_EVENT_NAME": "push",
        "GITHUB_REF": "refs/heads/" + BRANCH, "GITHUB_SHA": SOURCE,
        "GITHUB_WORKFLOW_SHA": SOURCE,
        "GITHUB_WORKFLOW_REF": REPOSITORY + "/" + SOURCE_WORKFLOW + "@refs/heads/" + BRANCH,
    }
    require(manifest["schema"] == SCHEMA and manifest["status"] == "rendered"
            and manifest["error"] is None and manifest["source_commit"] == SOURCE
            and manifest["producer"] == producer
            and manifest["command"] == ["python3", "blueprint/build.py"]
            and type(manifest["build_exit_code"]) is int and manifest["build_exit_code"] == 0
            and manifest["non_output_inputs_unchanged"] is True
            and manifest["acceptance"] == "rendered-output-only-no-mathematical-status-or-proof-acceptance",
            "Original manifest does not certify the exact unchanged successful normal render")
    require(set(inventory) == {"schema", "source_commit", "scope", "files"}
            and inventory["schema"] == SCHEMA and inventory["source_commit"] == SOURCE
            and inventory["scope"] == "All tracked files except the four generated outputs; a conservative superset of builder inputs.",
            "Unexpected source inventory contract")
    inputs = inventory["files"]
    require(set(inputs) == set(tree) - set(OUTPUTS)
            and manifest["source_inventory_count"] == TREE_FILES - 4,
            "Source inventory does not contain every frozen non-output file")
    for path, row in inputs.items():
        checked_record(row, tree[path], path)
    inventory_digest = sha(encoded(inputs))
    require(manifest["source_inventory_sha256_before"] == inventory_digest
            == manifest["source_inventory_sha256_after"],
            "Before/after source-inventory digests do not match exact frozen inputs")
    checked_record(manifest["input_inventory_file"], record(data["source-inputs.json"]), "source-inputs.json")
    checked_record(manifest["command_log"], record(data["command.log"]), "command.log")
    require(set(manifest["generated_outputs"]) == set(manifest["generated_outputs_before"]) == set(OUTPUTS),
            "Original manifest has the wrong generated output scope")
    for name in OUTPUTS:
        checked_record(manifest["generated_outputs_before"][name], tree[name], "original " + name)
        checked_record(manifest["generated_outputs"][name], record(data["generated/" + name]), name)
    differences = sum(manifest["generated_outputs_before"][name] != manifest["generated_outputs"][name]
                      for name in OUTPUTS)
    require(manifest["generated_files_diff_count"] == differences,
            "Generated-file difference count is inconsistent")
    elapsed = manifest["elapsed_seconds"]
    require(type(elapsed) in {int, float} and math.isfinite(elapsed) and elapsed >= 0,
            "Invalid original renderer elapsed time")
    require(len(data["command.log"]) <= 256 * 1024, "Successful builder log exceeds compact review bound")
    data["command.log"].decode("utf-8")
    return manifest


def main():
    repo = Path.cwd().resolve()
    receiver_source = consumer_guard(repo)
    directory = repo / ".render-receive-577a"
    directory.mkdir(exist_ok=False)

    def api(endpoint, filename):
        raw = subprocess.check_output(["gh", "api", endpoint], cwd=repo)
        (directory / filename).write_bytes(raw)
        return js(raw)

    run = api(f"repos/{REPOSITORY}/actions/runs/{RUN_ID}/attempts/{ATTEMPT}", "official-render-run.json")
    expected_run = {"id": RUN_ID, "run_attempt": ATTEMPT, "head_sha": SOURCE, "head_branch": BRANCH,
                    "event": "push", "path": SOURCE_WORKFLOW, "status": "completed", "conclusion": "success"}
    require(all(run.get(k) == v for k, v in expected_run.items())
            and all(run.get(k, {}).get("full_name") == REPOSITORY
                    for k in ("repository", "head_repository")),
            "Official renderer producer identity does not match")
    artifact = api(f"repos/{REPOSITORY}/actions/artifacts/{ARTIFACT_ID}", "official-render-artifact.json")
    expected_artifact = {"id": ARTIFACT_ID, "name": ARTIFACT_NAME, "expired": False,
                         "size_in_bytes": ZIP_BYTES, "digest": "sha256:" + ZIP_SHA256}
    expected_artifact_run = {"id": RUN_ID, "repository_id": 1477884363,
                            "head_repository_id": 1477884363, "head_branch": BRANCH, "head_sha": SOURCE}
    require(all(artifact.get(k) == v for k, v in expected_artifact.items())
            and artifact.get("workflow_run") == expected_artifact_run,
            "Official renderer artifact identity does not match")
    archive = directory / "original-render-artifact.zip"
    with archive.open("xb") as stream:
        subprocess.run(["gh", "api", f"repos/{REPOSITORY}/actions/artifacts/{ARTIFACT_ID}/zip"],
                       cwd=repo, stdout=stream, check=True)
    data = unpack(archive)
    frozen_repo = repo / ".render-frozen-577a"
    require(git(frozen_repo, "rev-parse", "HEAD").decode().strip() == SOURCE,
            "Frozen checkout is not the pinned original renderer source")
    tree = frozen_sources(frozen_repo)
    manifest = validate_packet(data, tree)
    require(consumer_guard(repo) == receiver_source, "Receiver source moved before blob publication")
    files = {name: record(raw) for name, raw in data.items()}
    validated = {
        "schema": REPORT_SCHEMA, "status": "validated-before-publication",
        "renderer_source_commit": SOURCE, "renderer_run_id": RUN_ID, "renderer_attempt": ATTEMPT,
        "artifact_id": ARTIFACT_ID, "original_zip_sha256": ZIP_SHA256, "original_zip_bytes": ZIP_BYTES,
        "source_tree_files": len(tree), "source_tree_inventory_sha256": TREE_SHA256,
        "source_input_files": TREE_FILES - 4, "files": files,
        "original_manifest": manifest, "command_log_text": data["command.log"].decode("utf-8"),
    }
    validated_bytes = encoded(validated)
    require(len(validated_bytes) <= 320 * 1024, "Validated receipt exceeds compact review bound")
    (directory / "validated-packet.json").write_bytes(validated_bytes)
    published = {}
    (directory / "publication-progress.json").write_bytes(encoded(published))
    # All bytes and provenance are validated before the first remote mutation.
    # These are the only POST operations: content-addressed, unreferenced blobs.
    for index, name in enumerate(sorted(PACKET_NAMES)):
        body = json.dumps({"content": base64.b64encode(data[name]).decode("ascii"),
                           "encoding": "base64"}).encode()
        raw = subprocess.check_output(
            ["gh", "api", "--method", "POST", f"repos/{REPOSITORY}/git/blobs", "--input", "-"],
            cwd=repo, input=body)
        response = js(raw)
        (directory / f"blob-response-{index}.json").write_bytes(raw)
        require(response.get("sha") == files[name]["git_blob_sha1"],
                "GitHub returned a different content-addressed blob identity")
        published[name] = {**files[name], "returned_git_blob_sha1": response["sha"],
                           "github_blob_url": response.get("url")}
        (directory / "publication-progress.json").write_bytes(encoded(published))
    report = {
        **validated, "status": "validated-and-unreferenced-blobs-created", "files": published,
        "receiver_source_commit": receiver_source,
        "receiver_helper_sha256": sha(Path(__file__).read_bytes()),
        "receiver_workflow_sha256": sha((repo / WORKFLOW).read_bytes()),
        "receiver_producer": {key: os.environ.get(key) for key in (
            "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA",
            "GITHUB_WORKFLOW_SHA", "GITHUB_WORKFLOW_REF", "GITHUB_REF", "GITHUB_EVENT_NAME")},
        "official_render_run_sha256": sha((directory / "official-render-run.json").read_bytes()),
        "official_render_artifact_sha256": sha((directory / "official-render-artifact.json").read_bytes()),
        "remote_operations": {"git_blobs_created": 7, "trees_created": 0, "commits_created": 0,
                              "refs_changed": 0, "pull_requests_created": 0},
        "acceptance": "source-bound-render-receipt-only-no-mathematical-status-or-proof-acceptance",
    }
    require(len(published) == 7, "Incomplete blob publication")
    final = encoded(report)
    require(len(final) <= 384 * 1024, "Compact receipt exceeds its publication bound")
    (directory / "receipt.json").write_bytes(final)
    print("CONTINUATION_RENDER_BLOBS_577A " + json.dumps(report, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
