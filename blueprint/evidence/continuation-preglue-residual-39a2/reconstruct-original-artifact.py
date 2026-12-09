#!/usr/bin/env python3
"""Reconstruct the unchanged provider ZIP from the committed binary parts.

This verifies byte preservation only. Use verify-original-evidence.py and
the independent original-contract review for the separate acceptance checks.
"""
import argparse
import hashlib
import json
from pathlib import Path
import re


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError("Duplicate manifest key: " + key)
        result[key] = value
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True,
                        help="New destination file; existing files are never overwritten")
    args = parser.parse_args()
    directory = Path(__file__).resolve().parent / "raw"
    manifest = json.loads((directory / "artifact-parts.json").read_text(),
                          object_pairs_hook=unique_object)
    if manifest["schema"] != "original-provider-artifact-parts-39a2/v1":
        raise ValueError("Unexpected artifact-parts schema")
    artifact_id = manifest["artifact_id"]
    if type(artifact_id) is not int or artifact_id <= 0:
        raise ValueError("Malformed provider artifact identifier")
    pieces, offset = [], 0
    for index, row in enumerate(manifest["parts"]):
        expected = f"provider-artifact.zip.part-{index:05d}"
        if row["path"] != expected or row["offset"] != offset:
            raise ValueError("Nonconsecutive or unsafe artifact part")
        if not re.fullmatch(r"[0-9a-f]{64}", row["sha256"]):
            raise ValueError("Malformed part digest")
        piece = (directory / expected).read_bytes()
        if len(piece) != row["bytes"] or hashlib.sha256(piece).hexdigest() != row["sha256"]:
            raise ValueError("Artifact part differs: " + expected)
        pieces.append(piece)
        offset += len(piece)
    original = b"".join(pieces)
    digest = hashlib.sha256(original).hexdigest()
    if not pieces or offset != manifest["artifact_bytes"] or digest != manifest["artifact_sha256"]:
        raise ValueError("Reconstructed bytes differ from the original provider artifact")
    with args.output.open("xb") as output:
        output.write(original)
    print(json.dumps({"artifact_id": artifact_id, "bytes": offset,
                      "sha256": digest, "output": str(args.output),
                      "acceptance": "byte preservation only; independent evidence and mathematical review required"},
                     indent=2))


if __name__ == "__main__":
    main()
