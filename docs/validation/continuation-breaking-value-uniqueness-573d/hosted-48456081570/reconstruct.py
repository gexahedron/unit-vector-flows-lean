#!/usr/bin/env python3
"""Reconstruct and authenticate the exact hosted provider ZIP; no Lean execution."""
import argparse
import hashlib
import json
import os
from pathlib import Path
import zipfile


def sha256_file(path):
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def verify_zip(path, manifest):
    expected = manifest["provider_zip"]
    if path.stat().st_size != expected["bytes"] or sha256_file(path) != expected["sha256"]:
        raise ValueError("Reconstructed provider ZIP size or SHA256 differs")
    with zipfile.ZipFile(path) as archive:
        if sorted(archive.namelist()) != ["evidence.sha256", "evidence.tar.gz", "manifest.json"]:
            raise ValueError("Unexpected provider ZIP inventory")
        inner = manifest["inner_archive"]
        member = archive.getinfo("evidence.tar.gz")
        if member.file_size != inner["bytes"]:
            raise ValueError("Inner archive size differs")
        h = hashlib.sha256()
        with archive.open(member) as stream:
            for block in iter(lambda: stream.read(1024 * 1024), b""):
                h.update(block)
        if h.hexdigest() != inner["sha256"]:
            raise ValueError("Inner archive SHA256 differs")
        if archive.getinfo("evidence.sha256").file_size > 256:
            raise ValueError("Oversized checksum record")
        if archive.read("evidence.sha256").decode().split() != [inner["sha256"], "evidence.tar.gz"]:
            raise ValueError("Original inner checksum record differs")
        if archive.getinfo("manifest.json").file_size > 1024 * 1024:
            raise ValueError("Oversized native evidence manifest")
        native = json.loads(archive.read("manifest.json"))
        if native["source_commit"] != manifest["source"]["integration_commit"]:
            raise ValueError("Native checked integration commit differs")
        identity = manifest["provider"]
        if (native["producer"]["GITHUB_RUN_ID"] != str(identity["run_id"])
                or native["producer"]["GITHUB_RUN_ATTEMPT"] != str(identity["attempt"])
                or native["producer"]["PR_HEAD_SHA"] != manifest["source"]["head_commit"]
                or native["producer"]["GITHUB_REPOSITORY"] != manifest["repository"]):
            raise ValueError("Native producer identity differs")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    here = Path(__file__).resolve().parent
    manifest = json.loads((here / "transport-manifest.json").read_text())
    if manifest["schema"] != "continuation-breaking-value-uniqueness-hosted-transport-573d/v1":
        raise ValueError("Unexpected transport schema")
    parts = manifest["provider_zip"]["parts"]
    if [p["index"] for p in parts] != list(range(len(parts))):
        raise ValueError("Part sequence is incomplete or unordered")
    output = args.output.resolve()
    if output.exists():
        verify_zip(output, manifest)
        print(f"Existing ZIP verified: {output}")
        return
    output.parent.mkdir(parents=True, exist_ok=True)
    temporary = output.with_name(output.name + ".reconstructing")
    created = False
    try:
        with temporary.open("xb") as stream:
            created = True
            for part in parts:
                if part["name"] != f"provider-artifact.zip.part-{part['index']:04d}":
                    raise ValueError("Unexpected part path")
                data = (here / part["name"]).read_bytes()
                if len(data) != part["bytes"] or hashlib.sha256(data).hexdigest() != part["sha256"]:
                    raise ValueError("Part size or SHA256 differs: " + part["name"])
                blob = hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()
                if blob != part["git_blob_sha"]:
                    raise ValueError("Part Git blob identity differs: " + part["name"])
                stream.write(data)
            stream.flush()
            os.fsync(stream.fileno())
        verify_zip(temporary, manifest)
        # A concurrent unrelated file must not be overwritten.
        os.link(temporary, output)
        temporary.unlink()
        print(f"Provider ZIP verified and reconstructed: {output}")
        print("Transport and native compiler evidence only; mathematical acceptance is a separate review.")
    finally:
        if created and temporary.exists():
            temporary.unlink()


if __name__ == "__main__":
    main()
