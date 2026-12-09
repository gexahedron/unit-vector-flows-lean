#!/usr/bin/env python3
"""Reconstruct and verify the complete durable evidence; execute no archived code."""
import argparse
import base64
import hashlib
import json
from pathlib import Path, PurePosixPath
import tarfile

HERE = Path(__file__).resolve().parent

def need(test, message):
    if not test:
        raise ValueError(message)

def sha(path):
    with path.open("rb") as source:
        return hashlib.file_digest(source, "sha256").hexdigest()

def safe(name):
    value = PurePosixPath(name)
    need(not value.is_absolute() and ".." not in value.parts and "\\" not in name
         and value.as_posix() == name and name not in ("", "."), "Unsafe archive path")
    return value

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True, help="New task-owned directory")
    args = parser.parse_args()
    need(not args.output.exists(), "Use a new output directory")
    index = json.loads((HERE / "archive-index.json").read_text())
    need(index["schema"] == "continuation-finite-energy-complete-evidence-parts-4210/v1",
         "Unexpected part-index schema")
    need(index["archive_name"] == "complete-evidence.tar.gz"
         and 0 <= index["uncompressed_file_bytes"] <= 256 * 1024**2, "Unexpected archive bound")
    args.output.mkdir(parents=True)
    archive = args.output / index["archive_name"]
    with archive.open("xb") as target:
        for number, row in enumerate(index["parts"]):
            need(row["name"] == f"complete-evidence.part-{number:04d}.b64", "Part sequence differs")
            path = HERE / row["name"]
            need(path.is_file() and not path.is_symlink() and path.stat().st_size == row["encoded_bytes"],
                 "Missing, linked or differently sized part")
            raw = path.read_bytes()
            need(hashlib.sha256(raw).hexdigest() == row["encoded_sha256"], "Encoded part digest differs")
            decoded = base64.b64decode(raw.strip(), validate=True)
            need(len(decoded) == row["decoded_bytes"]
                 and hashlib.sha256(decoded).hexdigest() == row["decoded_sha256"],
                 "Decoded part integrity differs")
            target.write(decoded)
    need(archive.stat().st_size == index["archive_bytes"] and sha(archive) == index["archive_sha256"],
         "Reconstructed complete archive differs")
    root = args.output / "contents"
    root.mkdir()
    seen, total, manifest = set(), 0, None
    with tarfile.open(archive, "r|gz") as tar:
        for member in tar:
            name = member.name
            safe(name)
            need(member.isfile() and name not in seen, "Linked, nonregular or duplicate tar member")
            seen.add(name)
            need(0 <= member.size <= 256 * 1024**2, "Oversized member")
            source = tar.extractfile(member)
            need(source is not None, "Missing member body")
            if manifest is None:
                need(name == "bundle-manifest.json" and member.size <= 4 * 1024**2,
                     "Expected bounded first manifest")
                raw = source.read()
                need(hashlib.sha256(raw).hexdigest() == index["bundle_manifest_sha256"],
                     "Bundle manifest digest differs")
                manifest = json.loads(raw)
                need(manifest["schema"] == "continuation-finite-energy-complete-evidence-bundle-4210/v1",
                     "Unexpected bundle schema")
                inventory = manifest["files"]
                need(len(inventory) == index["file_count"]
                     and manifest["uncompressed_file_bytes"] == index["uncompressed_file_bytes"],
                     "Complete inventory count or size differs")
                for path in inventory:
                    safe(path)
                (root / name).write_bytes(raw)
                continue
            need(name in inventory and member.size == inventory[name]["bytes"],
                 "Unlisted or differently sized member")
            total += member.size
            need(total <= index["uncompressed_file_bytes"], "Unpacked data exceeds exact bound")
            destination = root.joinpath(*PurePosixPath(name).parts)
            destination.parent.mkdir(parents=True, exist_ok=True)
            h, count = hashlib.sha256(), 0
            with destination.open("xb") as target:
                for block in iter(lambda: source.read(1024 * 1024), b""):
                    h.update(block)
                    count += len(block)
                    target.write(block)
            need(count == member.size and h.hexdigest() == inventory[name]["sha256"],
                 "Unpacked member digest differs")
    need(manifest is not None and seen == set(inventory) | {"bundle-manifest.json"}
         and total == index["uncompressed_file_bytes"], "Complete extracted inventory differs")
    original = root / "original/artifact.zip"
    need(original.stat().st_size == index["original_zip_bytes"]
         and sha(original) == index["original_zip_sha256"], "Original provider ZIP differs")
    print(json.dumps({"result": "complete-durable-evidence-reconstructed-and-rehashed",
                      "archive_sha256": index["archive_sha256"], "restored_files": len(inventory),
                      "original_artifact_zip": str(original), "contents": str(root)}, indent=2))

if __name__ == "__main__":
    main()
