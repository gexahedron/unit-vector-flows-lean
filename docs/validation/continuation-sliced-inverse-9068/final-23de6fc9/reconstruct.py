#!/usr/bin/env python3
"""Reconstruct and verify the complete owned evidence packet without Lean."""

from __future__ import annotations

import argparse
import base64
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import tarfile


def sha256(data: bytes) -> str:
    return hashlib.sha256(data).hexdigest()


def safe_relative(value: str) -> PurePosixPath:
    path = PurePosixPath(value)
    if path.is_absolute() or ".." in path.parts or not path.parts:
        raise ValueError(f"Unsafe packet path: {value!r}")
    return path


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, help="Write the verified compressed archive")
    parser.add_argument("--extract", type=Path, help="Extract into a new directory after verification")
    args = parser.parse_args()
    root = Path(__file__).resolve().parent
    wrapper = json.loads((root / "packet-manifest.json").read_text())
    chunks = []
    for part in wrapper["parts"]:
        encoded = (root / safe_relative(part["path"])).read_bytes()
        assert len(encoded) == part["bytes"] and sha256(encoded) == part["sha256"]
        chunks.append(base64.b64decode(encoded.strip(), validate=True))
    compressed = b"".join(chunks)
    assert len(compressed) == wrapper["archive"]["bytes"]
    assert sha256(compressed) == wrapper["archive"]["sha256"]
    contents = {}
    with tarfile.open(fileobj=io.BytesIO(compressed), mode="r:gz") as archive:
        members = archive.getmembers()
        assert len(members) == wrapper["archive"]["payload_files"]
        assert len({member.name for member in members}) == len(members)
        for member in members:
            safe_relative(member.name)
            assert member.isfile() and not member.issym() and not member.islnk()
            stream = archive.extractfile(member)
            assert stream is not None
            data = stream.read()
            assert len(data) == member.size
            contents[member.name] = data
    manifest = json.loads(contents["manifest.json"])
    assert manifest == wrapper["inner_manifest"]
    assert set(contents) == set(manifest["inventory"]) | {"manifest.json"}
    for name, expected in manifest["inventory"].items():
        data = contents[name]
        assert len(data) == expected["bytes"] and sha256(data) == expected["sha256"]
    mirrors = {
        "fresh-summary.json": "run/summary.json",
        "strict-results.json": "run/strict-results.json",
        "audit-transcript.json": "audit-transcript.json",
        "audit-transcript.log": "run/logs/JainFirst.Unconditional.ContinuationBreakingSlicedInverse.AuditScan.log",
    }
    for outside, inside in mirrors.items():
        assert (root / outside).read_bytes() == contents[inside], f"Readable mirror mismatch: {outside}"
    if args.output is not None:
        with args.output.open("xb") as output:
            output.write(compressed)
    if args.extract is not None:
        args.extract.mkdir(parents=True, exist_ok=False)
        for name, data in contents.items():
            destination = args.extract.joinpath(*safe_relative(name).parts)
            destination.parent.mkdir(parents=True, exist_ok=True)
            with destination.open("xb") as output:
                output.write(data)
    print(json.dumps({
        "verified": True, "source_commit": manifest["source_commit"],
        "archive_sha256": wrapper["archive"]["sha256"],
        "payload_files": len(contents), "owned_output_files": manifest["output_files"],
        "audit_total": manifest["audit_total"],
        "acceptance": manifest["acceptance"],
    }, indent=2, sort_keys=True))


if __name__ == "__main__":
    main()
