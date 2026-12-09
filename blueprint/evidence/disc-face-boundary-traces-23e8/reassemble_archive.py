#!/usr/bin/env python3
"""Reassemble the exact verified bounded ZIP; never extract or execute it."""

import argparse
import hashlib
import json
from pathlib import Path
import sys


ZIP_BYTES = 7417010
ZIP_SHA256 = "07929cf7f6d6d6514336eb8da2145fe9f9573f49414564b969f0dc4e2bb94cc4"
PART_BYTES = 393216


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_pairs(items):
    result = {}
    for key, value in items:
        require(key not in result, "Duplicate manifest key")
        result[key] = value
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--manifest", type=Path,
        default=Path(__file__).resolve().parent / "archive" / "archive-manifest.json")
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    raw_manifest = args.manifest.read_bytes()
    manifest = json.loads(raw_manifest, object_pairs_hook=unique_pairs)
    require(manifest["schema"] == "disc-trace-durable-archive-parts-23e8/v1" and
            manifest["original_bytes"] == ZIP_BYTES and
            manifest["original_sha256"] == ZIP_SHA256 and
            manifest["artifact_id"] == 16205096752 and
            manifest["helper_run_id"] == 48140525594, "Wrong original artifact identity")
    require(len(manifest["parts"]) == 19, "Expected exactly 19 ordered parts")
    chunks, total, whole = [], 0, hashlib.sha256()
    for index, row in enumerate(manifest["parts"]):
        name = f"owned-evidence.zip.part-{index:03d}"
        expected_size = min(PART_BYTES, ZIP_BYTES - total)
        require(row["path"] == name and row["offset"] == total and
                row["bytes"] == expected_size, "Wrong part name, order, offset or size")
        part = args.manifest.parent / name
        require(part.is_file() and not part.is_symlink(), "Part must be a regular file")
        with part.open("rb") as stream:
            raw = stream.read(PART_BYTES + 1)
        require(len(raw) == expected_size and
                hashlib.sha256(raw).hexdigest() == row["sha256"], "Part byte hash differs: " + name)
        git_blob = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        require(git_blob == row["git_blob_sha"], "Part Git blob identity differs: " + name)
        chunks.append(raw)
        whole.update(raw)
        total += len(raw)
    require(total == ZIP_BYTES and whole.hexdigest() == ZIP_SHA256,
            "Reassembled bytes differ from the independently verified original ZIP")
    # Exclusive creation refuses existing files, including symbolic links.
    # All source bytes have been verified before an output is created.
    with args.output.open("xb") as target:
        for raw in chunks:
            target.write(raw)
    print(json.dumps({"decision": "ORIGINAL_BOUNDED_ZIP_REASSEMBLED_AND_VERIFIED",
        "bytes": total, "sha256": whole.hexdigest(), "parts": len(chunks),
        "manifest_sha256": hashlib.sha256(raw_manifest).hexdigest(),
        "output": str(args.output.resolve())}, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError) as error:
        print(f"ARCHIVE_REASSEMBLY_REJECTED: {error}", file=sys.stderr)
        sys.exit(1)
