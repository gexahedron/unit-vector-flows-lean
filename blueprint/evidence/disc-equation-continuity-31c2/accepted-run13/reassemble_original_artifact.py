#!/usr/bin/env python3
"""Reconstruct and authenticate the exact original run13 Actions artifact ZIP."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import tempfile

SIZE = 7692358
SHA256 = "b92002efd363b2b4f49f6f948eb676e44437685cc1d86307e5ad650eb0eaf850"
GIT_BLOB = "3f04931d5aa865904fff0f3b975046ca1c2aac2a"
PART_SIZE = 524288
PART_COUNT = 15


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def blob_sha1(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--parts", type=Path,
        default=Path(__file__).resolve().parent / "original-artifact.parts")
    parser.add_argument("--output", type=Path, required=True,
        help="New output file; an existing file is never overwritten")
    args = parser.parse_args()
    manifest = json.loads((args.parts / "manifest.json").read_text(),
        object_pairs_hook=unique_object)
    require(manifest["schema"] == "disc-equation-original-artifact-multipart-31c2/v1",
        "Unexpected multipart manifest schema")
    require(manifest["original"] == {"file_name": "artifact.zip", "bytes": SIZE,
        "sha256": SHA256, "git_blob_sha1": GIT_BLOB}, "Original ZIP identity changed")
    require(manifest["part_size_bytes"] == PART_SIZE and
        manifest["part_count"] == PART_COUNT and len(manifest["parts"]) == PART_COUNT,
        "Unexpected part size or count")
    expected_names = {f"part-{i:04d}.bin" for i in range(1, PART_COUNT + 1)}
    require({p.name for p in args.parts.glob("part-*.bin")} == expected_names,
        "Missing or unexpected part files")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    require(not args.output.exists(), "Output already exists")
    full_sha = hashlib.sha256()
    full_git = hashlib.sha1(f"blob {SIZE}\0".encode())
    written = 0
    temporary = None
    try:
        with tempfile.NamedTemporaryFile(prefix=".run13-reassembly-",
                dir=args.output.parent, delete=False) as output:
            temporary = Path(output.name)
            for index, part in enumerate(manifest["parts"], 1):
                name = f"part-{index:04d}.bin"
                expected_size = PART_SIZE if index < PART_COUNT else SIZE % PART_SIZE
                require(part["index"] == index and part["path"] == name and
                    part["bytes"] == expected_size, "Invalid ordered part descriptor")
                path = args.parts / name
                require(path.is_file() and not path.is_symlink(), "Part is not a regular file")
                data = path.read_bytes()
                require(len(data) == expected_size, "Part size mismatch: " + name)
                require(hashlib.sha256(data).hexdigest() == part["sha256"],
                    "Part SHA256 mismatch: " + name)
                require(blob_sha1(data) == part["git_blob_sha1"],
                    "Part Git blob SHA1 mismatch: " + name)
                output.write(data)
                full_sha.update(data)
                full_git.update(data)
                written += len(data)
        require(written == SIZE and full_sha.hexdigest() == SHA256 and
            full_git.hexdigest() == GIT_BLOB, "Reconstructed original ZIP identity mismatch")
        # The temporary file is adjacent, so this publishes atomically without
        # overwriting a file that appeared while reconstruction was running.
        os.link(temporary, args.output)
        print(json.dumps({"output": str(args.output), "bytes": written,
            "sha256": full_sha.hexdigest(), "git_blob_sha1": full_git.hexdigest(),
            "verified_parts": PART_COUNT}, sort_keys=True))
    finally:
        if temporary is not None:
            temporary.unlink(missing_ok=True)


if __name__ == "__main__":
    main()
