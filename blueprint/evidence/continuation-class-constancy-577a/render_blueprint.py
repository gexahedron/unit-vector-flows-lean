#!/usr/bin/env python3
"""Source-bound normal blueprint rendering with a bounded cloud-readable packet.

This executes the unchanged builder without freeze/relayout arguments. It has no
GitHub write operation, changes no action status, and accepts no Lean proof.
"""
from __future__ import annotations

import base64
import hashlib
import json
import os
from pathlib import Path
import shutil
import stat
import subprocess
import sys
import time

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/continuation-class-local-constancy-20261209-577a"
WORKFLOW = ".github/workflows/continuation-class-blueprint-577a.yml"
OUTPUTS = (
    "blueprint/index.html",
    "blueprint/dependency_graph.svg",
    "blueprint/archived.html",
    "blueprint/bundled.html",
)
PREFIX = "JAIN_BLUEPRINT_577A "
CHUNK_BYTES = 24 * 1024  # Divisible by three: base64 chunks can be concatenated.
MAX_FILE_BYTES = 16 * 1024**2
MAX_PACKET_BYTES = 24 * 1024**2
SCHEMA = "continuation-class-blueprint-render-577a/v1"


def encoded(value) -> bytes:
    return (json.dumps(value, sort_keys=True, indent=2) + "\n").encode()


def git(repo: Path, *arguments: str) -> bytes:
    return subprocess.check_output(["git", *arguments], cwd=repo)


def file_record(path: Path, mode: str = "100644") -> dict:
    info = path.lstat()
    if mode == "120000":
        if not stat.S_ISLNK(info.st_mode):
            raise ValueError("Tracked symbolic-link mode changed: " + str(path))
        value = os.fsencode(os.readlink(path))
        blocks, size = (value,), len(value)
        stream = None
    else:
        if mode not in {"100644", "100755"} or not stat.S_ISREG(info.st_mode):
            raise ValueError("Expected a regular tracked input: " + str(path))
        actual_mode = "100755" if info.st_mode & 0o111 else "100644"
        if actual_mode != mode:
            raise ValueError("Tracked executable mode changed: " + str(path))
        size = info.st_size
        stream = path.open("rb")
        blocks = iter(lambda: stream.read(1024 * 1024), b"")
    sha256 = hashlib.sha256()
    blob = hashlib.sha1(b"blob " + str(size).encode() + b"\0")
    observed = 0
    try:
        for block in blocks:
            observed += len(block)
            sha256.update(block)
            blob.update(block)
    finally:
        if stream is not None:
            stream.close()
    if observed != size:
        raise ValueError("File changed during hashing: " + str(path))
    return {"bytes": size, "sha256": sha256.hexdigest(),
            "git_blob_sha1": blob.hexdigest(), "mode": mode}


def source_inventory(repo: Path) -> dict:
    result = {}
    for row in git(repo, "ls-files", "--stage", "-z").split(b"\0"):
        if not row:
            continue
        header, raw_path = row.split(b"\t", 1)
        mode, expected_oid, stage = header.decode().split()
        name = raw_path.decode("utf-8")
        if stage != "0":
            raise ValueError("Unmerged tracked input: " + name)
        if name in OUTPUTS:
            continue
        record = file_record(repo / name, mode)
        if record["git_blob_sha1"] != expected_oid:
            raise ValueError("Input differs from its frozen Git blob: " + name)
        result[name] = record
    return result


def source_guard(repo: Path, source: str) -> None:
    expected = {
        "GITHUB_ACTIONS": "true", "GITHUB_REPOSITORY": REPOSITORY,
        "GITHUB_EVENT_NAME": "push", "GITHUB_REF": "refs/heads/" + BRANCH,
        "GITHUB_SHA": source, "GITHUB_WORKFLOW_SHA": source,
        "GITHUB_WORKFLOW_REF": REPOSITORY + "/" + WORKFLOW + "@refs/heads/" + BRANCH,
    }
    if any(os.environ.get(key) != value for key, value in expected.items()):
        raise ValueError("Render producer is not the exact reviewed own-branch push")
    if git(repo, "rev-parse", "HEAD").decode().strip() != source:
        raise ValueError("Render checkout moved from the producer source")
    subprocess.run(["git", "diff", "--cached", "--quiet", "HEAD"], cwd=repo, check=True)


def emit_packet(packet: Path, names: list[str], source: str) -> None:
    records = {name: file_record(packet / name) for name in sorted(names)}
    total = sum(record["bytes"] for record in records.values())
    if total > MAX_PACKET_BYTES or any(record["bytes"] > MAX_FILE_BYTES for record in records.values()):
        raise ValueError("Render packet exceeds the bounded log transport budget")
    for record in records.values():
        record["chunks"] = max(1, (record["bytes"] + CHUNK_BYTES - 1) // CHUNK_BYTES)
    producer = {key: os.environ[key] for key in
                ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_WORKFLOW_SHA")}
    def emit(value):
        print(PREFIX + json.dumps(value, sort_keys=True, separators=(",", ":")), flush=True)
    emit({"kind": "begin", "schema": SCHEMA, "source_commit": source,
          "producer": producer, "raw_chunk_bytes": CHUNK_BYTES,
          "total_raw_bytes": total, "files": records})
    for name, record in records.items():
        observed = hashlib.sha256()
        with (packet / name).open("rb") as stream:
            for index in range(record["chunks"]):
                block = stream.read(CHUNK_BYTES)
                observed.update(block)
                emit({"kind": "chunk", "source_commit": source, "path": name,
                      "index": index, "count": record["chunks"],
                      "data_base64": base64.b64encode(block).decode("ascii")})
            if stream.read(1):
                raise ValueError("Packet file grew during transport: " + name)
        if observed.hexdigest() != record["sha256"]:
            raise ValueError("Packet file changed during transport: " + name)
    emit({"kind": "end", "schema": SCHEMA, "source_commit": source,
          "file_count": len(records), "total_raw_bytes": total,
          "manifest_sha256": records["manifest.json"]["sha256"]})


def main() -> int:
    repo = Path.cwd().resolve()
    source = git(repo, "rev-parse", "HEAD").decode().strip()
    source_guard(repo, source)
    packet = repo / ".blueprint-render-577a"
    packet.mkdir(exist_ok=False)
    log = packet / "command.log"
    before_outputs = {name: file_record(repo / name) for name in OUTPUTS}
    command = ["python3", "blueprint/build.py"]
    status, error, returncode = "blocked", None, None
    before_hash, after_hash = None, None
    before, after, output_records = {}, {}, {}
    started = time.time()
    try:
        before = source_inventory(repo)
        before_hash = hashlib.sha256(encoded(before)).hexdigest()
        inventory = {"schema": SCHEMA, "source_commit": source,
                     "scope": "All tracked files except the four generated outputs; a conservative superset of builder inputs.",
                     "files": before}
        (packet / "source-inputs.json").write_bytes(encoded(inventory))
        with log.open("wb") as stream:
            result = subprocess.run(command, cwd=repo, stdout=stream, stderr=subprocess.STDOUT)
        returncode = result.returncode
        source_guard(repo, source)
        after = source_inventory(repo)
        after_hash = hashlib.sha256(encoded(after)).hexdigest()
        if before != after:
            raise ValueError("Normal builder changed a non-output source input")
        if returncode != 0:
            raise RuntimeError("Unchanged normal builder exited with code " + str(returncode))
        changed = set(git(repo, "diff", "--name-only", "-z", "HEAD").decode().split("\0")) - {""}
        if not changed <= set(OUTPUTS):
            raise ValueError("Normal builder changed files outside its four declared outputs")
        for name in OUTPUTS:
            record = file_record(repo / name)
            destination = packet / "generated" / name
            destination.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(repo / name, destination)
            if file_record(destination) != record:
                raise ValueError("Generated output changed during packaging: " + name)
            output_records[name] = record
        status = "rendered"
    except Exception as exc:
        error = type(exc).__name__ + ": " + str(exc)
    if not log.exists():
        log.write_text("Builder was not started; see manifest error.\n")
    if not (packet / "source-inputs.json").exists():
        (packet / "source-inputs.json").write_bytes(encoded({
            "schema": SCHEMA, "source_commit": source, "status": "inventory-incomplete", "files": before}))
    manifest = {
        "schema": SCHEMA, "status": status, "error": error, "source_commit": source,
        "producer": {key: os.environ.get(key) for key in (
            "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_EVENT_NAME",
            "GITHUB_REF", "GITHUB_SHA", "GITHUB_WORKFLOW_SHA", "GITHUB_WORKFLOW_REF")},
        "command": command, "build_exit_code": returncode, "elapsed_seconds": time.time() - started,
        "source_inventory_count": len(before), "source_inventory_sha256_before": before_hash,
        "source_inventory_sha256_after": after_hash,
        "non_output_inputs_unchanged": bool(before) and before == after,
        "input_inventory_file": file_record(packet / "source-inputs.json"),
        "command_log": file_record(log), "generated_outputs": output_records,
        "generated_outputs_before": before_outputs,
        "generated_files_diff_count": sum(before_outputs[name] != row for name, row in output_records.items()),
        "acceptance": "rendered-output-only-no-mathematical-status-or-proof-acceptance",
    }
    (packet / "manifest.json").write_bytes(encoded(manifest))
    names = ["manifest.json", "source-inputs.json", "command.log"]
    if status == "rendered":
        names.extend("generated/" + name for name in OUTPUTS)
    emit_packet(packet, names, source)
    return 0 if status == "rendered" else 1


if __name__ == "__main__":
    raise SystemExit(main())
