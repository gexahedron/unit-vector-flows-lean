#!/usr/bin/env python3
"""Materialize exact compact inputs, then run the unchanged quiet verifier.

Compression and part reassembly provide byte transport only. The frozen
reviewer remains solely responsible for all source/compiler/audit acceptance.
"""
from __future__ import annotations
import argparse
import gzip
import hashlib
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tempfile

MIB = 1024 * 1024
MAX_STORED = 191 * 1024
PART_BYTES = 128 * 1024
PROOF = "3f924377866a9811ab9d4de8891e681ade14f1e9"
CONTROLLER = "3d62684634541edda97a9a5b2bcae3f8805d4b32"
PINNED = {
    "reviewers/direct-checkpoint-review-quiet.py": "a34efe02f283c734e0c927dfc338397dc34416389fb49a37a725f04d1947ccca",
    "reviewers/base-review.py": "dc33b7f21dccb658f5073f3561e47bd28d743436e1c5281b2ac220be83e2f9a7",
    "reviewers/independent-checker-source-review.json": "f75a7e4b41f96a44a99fbd8a6748bb65b88e670034fb9be671baa05db5736d46",
    "reviewers/source-preservation.json": "b43e96192a1dcb4bb8a40786e11bb6d5949a314de9986a98d6d7c8a17125a81d",
    "reviewers/existing-source-closure.json": "e0e68a30b76d041d04ee58706d9181b367a1157d04de7d89d08af25736ecc1e8",
    "reviewers/new-owned-source-deps.json": "a3a602c92c8872a76615f2c6b49817abc8f9447177f09d6e0d32f8a2b2d52623",
    "controller/.github/workflows/autonomous-weights-cached-check-6c82.yml": "b44fcbbf6deace32d34622699c87827902abf65c9ce8e6812d00f1d0e568be1e",
    "controller/tools/lean/autonomous_weights_cached_check_6c82.py": "acbef1b275e28fc9c24ad220a478527786e1d7ede557476b51a41f89d4618e8f",
    "primary/commit.json": "f601ecc44e752b157254b31bc287b3ca218d156932d29503161b4dffbc92f548",
    "primary/source-files.json": "1dda615507f0c4673098da6a5dfaf0bfdf3b90c3045ae7c5772e5f60958a6f6f",
}
DYNAMIC = {"primary/run.json", "primary/jobs.json", "primary/artifact.json", "primary/job.log", "raw/provider-compact.zip"}
OTHER = {"verification.json", "source-sparse-patterns.txt", "REPLAY.md", "replay.py"}

def require(ok, message):
    if not ok:
        raise ValueError(message)

def digest(path):
    with Path(path).open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()

def pairs(items):
    value = {}
    for key, item in items:
        require(key not in value, "Duplicate JSON key: " + key)
        value[key] = item
    return value

def local_file(root, name):
    path = PurePosixPath(name)
    require(name and len(name) <= 1024 and not path.is_absolute() and path.as_posix() == name
            and all(x not in {"", ".", ".."} for x in path.parts) and "\\" not in name
            and not any(ord(x) < 32 for x in name), "Noncanonical stored path")
    value = root
    for part in path.parts:
        value /= part
        require(not value.is_symlink(), "Symlink in stored input path")
    require(value.is_file(), "Missing stored input: " + name)
    return value

def decoded_limit(name):
    return 513 * MIB if name == "raw/provider-compact.zip" else 96 * MIB if name == "primary/job.log" else 32 * MIB

def materialize_one(root, destination, name, entry):
    require(name in set(PINNED) | DYNAMIC | OTHER, "Unexpected logical input")
    require(entry["state"] == "ready", "Input is still pending: " + name)
    expected, parts = entry["decoded"], entry["storage"]
    size, sha = expected["bytes"], expected["sha256"]
    require(type(size) is int and 0 <= size <= decoded_limit(name)
            and isinstance(sha, str) and re.fullmatch("[0-9a-f]{64}", sha), "Invalid decoded size/hash")
    if name in PINNED:
        require(sha == PINNED[name], "Frozen logical input hash changed: " + name)
    codec = entry["encoding"]
    require(codec in {"identity", "gzip"} and isinstance(parts, list) and 1 <= len(parts) <= 4104,
            "Unsupported encoding or part count")
    split = codec == "identity" and name == "raw/provider-compact.zip" and size > MAX_STORED
    require((not split and len(parts) == 1) or (split and len(parts) == (size + PART_BYTES - 1) // PART_BYTES),
            "Unexpected number of storage parts")
    sources = []
    for i, part in enumerate(parts):
        wanted = name + (f".part-{i:05d}" if split else ".gz" if codec == "gzip" else "")
        require(part["path"] == wanted and type(part["bytes"]) is int
                and 0 <= part["bytes"] <= MAX_STORED
                and isinstance(part["sha256"], str) and re.fullmatch("[0-9a-f]{64}", part["sha256"]),
                "Storage path/order/size/hash differs")
        if split:
            require(part["bytes"] == min(PART_BYTES, size - i * PART_BYTES), "Incorrect part boundary")
        source = local_file(root, part["path"])
        require(source.stat().st_size == part["bytes"] and digest(source) == part["sha256"],
                "Stored part bytes differ: " + part["path"])
        sources.append(source)
    target = destination / name
    target.parent.mkdir(parents=True, exist_ok=True)
    total, actual = 0, hashlib.sha256()
    with target.open("xb") as output:
        for source in sources:
            opener = gzip.open if codec == "gzip" else open
            with opener(source, "rb") as decoded:
                while block := decoded.read(min(MIB, size - total + 1)):
                    total += len(block)
                    require(total <= size, "Decoded bytes exceed the declared bound")
                    actual.update(block)
                    output.write(block)
    require(total == size and actual.hexdigest() == sha, "Decoded original bytes differ: " + name)
    return target

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--output", type=Path)
    parser.add_argument("--report", type=Path, required=True)
    parser.add_argument("--work-dir", type=Path, help="External temporary materialization parent; defaults to report parent")
    parser.add_argument("--preflight", action="store_true")
    parser.add_argument("--show-command", action="store_true")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    try:
        require(sys.version_info >= (3, 11), "Python 3.11 or newer is required")
        repo, report = args.repo.resolve(strict=True), args.report.resolve()
        output = args.output.resolve() if args.output is not None else None
        require(args.preflight or output is not None, "Full replay requires --output")
        work = (args.work_dir or report.parent).resolve()
        for path in [report, work] + ([output] if output is not None else []):
            require(not path.is_relative_to(root) and not path.is_relative_to(repo),
                    "Materialization, output and report must be external to bundle and source")
        require(not report.exists() and (output is None or not output.exists()), "Output/report already exists")
        require(output is None or not work.is_relative_to(output), "Temporary parent must not lie inside the future output")
        manifest_path = local_file(root, "packet-inventory.json")
        require(manifest_path.stat().st_size <= MAX_STORED, "Manifest exceeds the bounded publication size")
        manifest = json.loads(manifest_path.read_text(), object_pairs_hook=pairs)
        require(manifest["schema"] == "jain-6c82-compact-publication/v3" and manifest["proof_commit"] == PROOF
                and manifest["producer"]["commit"] == CONTROLLER, "Manifest release identity differs")
        entries = manifest["files"]
        require(set(entries) <= set(PINNED) | DYNAMIC | OTHER, "Unexpected logical manifest input")
        needed = set(PINNED) | (set() if args.preflight else DYNAMIC)
        require(needed <= set(entries), "Required original input missing from manifest")
        work.mkdir(parents=True, exist_ok=True)
        total = 0
        for name in needed:
            entry = entries[name]
            require(entry["state"] == "ready" and type(entry["decoded"]["bytes"]) is int
                    and 0 <= entry["decoded"]["bytes"] <= decoded_limit(name), "Pending/oversize decoded input")
            total += entry["decoded"]["bytes"]
        require(shutil.disk_usage(work).free >= total + 64 * MIB, "Insufficient external materialization space")
        with tempfile.TemporaryDirectory(prefix="jain-6c82-decoded-", dir=work) as temporary:
            decoded = Path(temporary)
            for name in sorted(needed):
                materialize_one(root, decoded, name, entries[name])
            command = [sys.executable, str(decoded / "reviewers/direct-checkpoint-review-quiet.py"),
                "--repo", str(repo), "--primary", str(decoded / "primary"),
                "--controller-source", str(decoded / "controller"), "--zip", str(decoded / "raw/provider-compact.zip"),
                "--base-reviewer", str(decoded / "reviewers/base-review.py"),
                "--source-preservation", str(decoded / "reviewers/source-preservation.json"),
                "--closure", str(decoded / "reviewers/existing-source-closure.json"),
                "--new-source-deps", str(decoded / "reviewers/new-owned-source-deps.json"), "--report", str(report)]
            if output is not None:
                command += ["--output", str(output)]
            if args.preflight:
                command += ["--preflight"]
            if args.show_command:
                print(json.dumps({"mode": "argument-preview-only", "accepted": False, "argv": command}, indent=2))
                return 0
            return subprocess.run(command, check=False).returncode
    except Exception as error:
        print(json.dumps({"accepted": False, "status": "transport-materialization-failed",
                          "error": type(error).__name__ + ": " + str(error)}), file=sys.stderr)
        return 1

if __name__ == "__main__":
    raise SystemExit(main())
