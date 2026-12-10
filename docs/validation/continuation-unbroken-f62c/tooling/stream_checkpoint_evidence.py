"""Verify a GitHub checkpoint ZIP in one stream; save only small run evidence.

This never restores Lean artifacts or accepts mathematical claims. The expected
artifact metadata and producer identity must come from authenticated GitHub API
responses. A signed download URL is read from a separate local text file and is
never written into the receipt.
"""
from __future__ import annotations

import argparse
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import struct
import tarfile
import time
import urllib.request
import zipfile
import zlib


def require(condition, message):
    if not condition:
        raise ValueError(message)


def unique_object(items):
    out = {}
    for key, value in items:
        require(key not in out, f"Duplicate JSON key: {key}")
        out[key] = value
    return out


def parse_json(raw):
    return json.loads(raw, object_pairs_hook=unique_object)


class RangeReader(io.RawIOBase):
    """Small, bounded range reads used only for the ZIP directory/checksum."""

    def __init__(self, url, expected_size):
        super().__init__()
        self.url = url
        self.size = expected_size
        self.position = 0
        self.range_bytes = 0
        self.spans = []

    def readable(self):
        return True

    def seekable(self):
        return True

    def tell(self):
        return self.position

    def seek(self, offset, whence=io.SEEK_SET):
        position = offset if whence == io.SEEK_SET else (
            self.position + offset if whence == io.SEEK_CUR else self.size + offset)
        require(whence in (io.SEEK_SET, io.SEEK_CUR, io.SEEK_END), "Invalid seek mode")
        require(0 <= position <= self.size, "Out-of-bounds ZIP seek")
        self.position = position
        return position

    def read(self, size=-1):
        size = self.size - self.position if size < 0 else min(size, self.size - self.position)
        require(size <= 2 * 1024**2, "Unexpected large ZIP directory range")
        if not size:
            return b""
        start, end = self.position, self.position + size - 1
        request = urllib.request.Request(self.url, headers={
            "Range": f"bytes={start}-{end}", "Accept-Encoding": "identity"})
        with urllib.request.urlopen(request, timeout=60) as response:
            require(response.status == 206, "Server did not honor bounded Range request")
            require(response.headers.get("Content-Range") == f"bytes {start}-{end}/{self.size}",
                    "Unexpected Content-Range")
            result = response.read(size + 1)
        require(len(result) == size, "Truncated or oversized range response")
        self.position += size
        self.range_bytes += size
        require(self.range_bytes <= 8 * 1024**2, "ZIP metadata exceeds range byte budget")
        self.spans.append((start, result))
        return result


class HashReader:
    def __init__(self, stream, limit, spans=()):
        self.stream, self.limit = stream, limit
        self.count = 0
        self.sha256 = hashlib.sha256()
        self.spans = tuple(spans)
        self.bound_range_bytes = 0

    def read(self, size=-1):
        remaining = self.limit - self.count
        size = remaining if size < 0 else min(size, remaining)
        if not size:
            return b""
        result = self.stream.read(size)
        require(result, "Unexpected end of ZIP stream")
        require(len(result) <= size, "Oversized stream read")
        for start, expected in self.spans:
            left = max(start, self.count)
            right = min(start + len(expected), self.count + len(result))
            if left < right:
                require(result[left-self.count:right-self.count] == expected[left-start:right-start],
                        "ZIP Range response differs from authenticated full stream")
                self.bound_range_bytes += right - left
        self.count += len(result)
        self.sha256.update(result)
        return result

    def drain(self):
        while self.count < self.limit:
            self.read(min(1024**2, self.limit - self.count))


class MemberReader(HashReader):
    def __init__(self, stream, limit):
        super().__init__(stream, limit)
        self.crc32 = 0

    def read(self, size=-1):
        result = super().read(size)
        self.crc32 = zlib.crc32(result, self.crc32)
        return result


def safe_member(name):
    path = PurePosixPath(name)
    return (not path.is_absolute() and ".." not in path.parts and "\\" not in name
            and path.as_posix() == name and name not in ("", "."))


def verify(args):
    artifact = parse_json(args.artifact_metadata.read_text())
    require(artifact["workflow_run"]["id"] == args.run_id, "Artifact belongs to another run")
    require(artifact["workflow_run"]["head_sha"] == args.proof_head, "Wrong artifact proof head")
    require(artifact["name"] == f"lean-checkpoint-{args.attempt}", "Wrong artifact attempt/name")
    require(artifact.get("expired") is False, "Artifact is expired")
    digest = artifact["digest"]
    require(re.fullmatch(r"sha256:[0-9a-f]{64}", digest) is not None, "Missing provider digest")
    expected_zip_sha = digest.split(":", 1)[1]
    zip_size = artifact["size_in_bytes"]
    require(0 < zip_size <= 16 * 1024**3, "Unexpected artifact size")
    url = args.download_url_file.read_text().strip()
    require(url.startswith(("https://", "http://127.0.0.1:")), "Unexpected artifact URL scheme")
    require(not args.output.exists(), "Evidence output must be a new directory")
    args.output.mkdir(parents=True)
    pending = args.output / "pending"
    pending.mkdir()
    started = time.time()
    ranges = RangeReader(url, zip_size)
    with zipfile.ZipFile(ranges) as archive:
        names = archive.namelist()
        require(sorted(names) == ["checkpoint.sha256", "checkpoint.tar.gz"], "Unexpected ZIP inventory")
        infos = {name: archive.getinfo(name) for name in names}
        for info in infos.values():
            require(not (info.flag_bits & 1), "Encrypted ZIP entry")
            require(info.compress_type == zipfile.ZIP_STORED, "Expected stored checkpoint ZIP")
            require(info.compress_size == info.file_size, "Unexpected ZIP size encoding")
        require(infos["checkpoint.sha256"].file_size <= 1024, "Oversized checkpoint checksum")
        checksum = archive.read("checkpoint.sha256").decode("ascii")
        match = re.fullmatch(r"([0-9a-f]{64})[ \t]+checkpoint\.tar\.gz\n?", checksum)
        require(match is not None, "Invalid checkpoint checksum file")
        expected_tar_sha = match.group(1)
        info = infos["checkpoint.tar.gz"]
        ranges.seek(info.header_offset)
        header = ranges.read(30)
        fields = struct.unpack("<4s5H3I2H", header)
        require(fields[0] == b"PK\x03\x04", "Invalid checkpoint ZIP local header")
        require(fields[3] == zipfile.ZIP_STORED, "ZIP local compression mismatch")
        name = ranges.read(fields[-2])
        require(name == b"checkpoint.tar.gz", "ZIP local name mismatch")
        data_start = info.header_offset + 30 + fields[-2] + fields[-1]
        require(data_start + info.compress_size <= zip_size, "ZIP member exceeds artifact")
    request = urllib.request.Request(url, headers={"Accept-Encoding": "identity"})
    saved, member_hashes, members_seen = {}, {}, set()
    metadata = None
    total_unpacked = saved_bytes = 0
    with urllib.request.urlopen(request, timeout=60) as response:
        require(response.status == 200, "Expected full ZIP stream response")
        length = response.headers.get("Content-Length")
        require(length is None or int(length) == zip_size, "Provider ZIP length mismatch")
        outer = HashReader(response, zip_size, ranges.spans)
        while outer.count < data_start:
            outer.read(min(1024**2, data_start - outer.count))
        checkpoint = MemberReader(outer, info.compress_size)
        with tarfile.open(fileobj=checkpoint, mode="r|gz") as tar:
            for member in tar:
                require(member.isfile() and safe_member(member.name), "Unsafe checkpoint member")
                require(member.name not in members_seen, "Duplicate checkpoint member")
                members_seen.add(member.name)
                total_unpacked += member.size
                require(total_unpacked <= 64 * 1024**3, "Checkpoint exceeds unpacked byte budget")
                if metadata is None:
                    require(member.name == "checkpoint.json", "Checkpoint manifest must be first")
                    require(member.size <= 64 * 1024**2, "Oversized checkpoint manifest")
                    raw = tar.extractfile(member).read()
                    metadata = parse_json(raw)
                    require(metadata["schema"] == "jain-lean-checkpoint-v1", "Wrong checkpoint schema")
                    require(metadata["source_commit"] == args.checked_source, "Wrong checked source")
                    producer = metadata["producer"]
                    require(producer["GITHUB_REPOSITORY"] == "gexahedron/unit-vector-flows-lean", "Wrong producer repository")
                    require(producer["GITHUB_RUN_ID"] == str(args.run_id), "Wrong producer run")
                    require(producer["GITHUB_RUN_ATTEMPT"] == str(args.attempt), "Wrong producer attempt")
                    require(producer["GITHUB_SHA"] == args.checked_source, "Wrong producer source")
                    require(producer["GITHUB_EVENT_NAME"] == "pull_request", "Unexpected producer event")
                    expected = metadata["files_sha256"]
                    require(isinstance(expected, dict) and "checkpoint.json" not in expected, "Invalid checkpoint inventory")
                    for name, value in expected.items():
                        require(safe_member(name) and (name.startswith(f"cache/{args.abi}/") or name.startswith("runs/")), "Unexpected checkpoint path")
                        require(re.fullmatch(r"[0-9a-f]{64}", value) is not None, "Invalid checkpoint member digest")
                    (pending / "checkpoint.json").write_bytes(raw)
                    saved["checkpoint.json"] = hashlib.sha256(raw).hexdigest()
                    saved_bytes += len(raw)
                    continue
                require(member.name in expected, "Unexpected checkpoint file")
                keep = member.name.startswith("runs/") and (
                    member.name.endswith(".json") or "/logs/" in member.name)
                require(not keep or member.size <= 64 * 1024**2, "Oversized evidence member")
                digest = hashlib.sha256()
                data = bytearray() if keep else None
                with tar.extractfile(member) as source:
                    count = 0
                    while chunk := source.read(1024**2):
                        digest.update(chunk)
                        count += len(chunk)
                        if keep:
                            data.extend(chunk)
                require(count == member.size, "Truncated checkpoint file")
                value = digest.hexdigest()
                require(value == expected[member.name], f"Checkpoint hash mismatch: {member.name}")
                if member.name.startswith("runs/"):
                    member_hashes[member.name] = value
                if keep:
                    saved_bytes += len(data)
                    require(saved_bytes <= 256 * 1024**2, "Evidence extraction exceeds byte budget")
                    target = pending.joinpath(*PurePosixPath(member.name).parts)
                    target.parent.mkdir(parents=True, exist_ok=True)
                    with target.open("xb") as output:
                        output.write(data)
                    saved[member.name] = value
        require(metadata is not None, "Empty checkpoint")
        require(members_seen == set(expected) | {"checkpoint.json"}, "Checkpoint inventory mismatch")
        checkpoint.drain()
        require(checkpoint.sha256.hexdigest() == expected_tar_sha, "Checkpoint archive digest mismatch")
        require(checkpoint.crc32 == info.CRC, "Checkpoint ZIP CRC mismatch")
        outer.drain()
        require(response.read(1) == b"", "Oversized provider ZIP stream")
        require(outer.sha256.hexdigest() == expected_zip_sha, "Provider ZIP digest mismatch")
        require(outer.bound_range_bytes == ranges.range_bytes, "ZIP Range metadata not fully bound")
    final = args.output / "verified-evidence"
    pending.rename(final)
    report = {
        "schema": "jain-f62c-streamed-checkpoint-evidence-v1",
        "status": "provider-zip-checkpoint-and-all-member-hashes-verified",
        "mathematical_acceptance": False,
        "compiler_receipt_review": "required independently",
        "artifact_id": artifact["id"], "provider_zip_sha256": expected_zip_sha,
        "provider_zip_bytes": zip_size, "checkpoint_sha256": expected_tar_sha,
        "proof_head": args.proof_head, "checked_source": args.checked_source,
        "run_id": args.run_id, "attempt": args.attempt,
        "member_count": len(members_seen), "unpacked_bytes_verified": total_unpacked,
        "range_bytes": ranges.range_bytes,
        "range_bytes_bound_to_full_stream": outer.bound_range_bytes,
        "extracted_bytes": saved_bytes,
        "saved_sha256": saved, "run_member_sha256": member_hashes,
        "elapsed_seconds": time.time() - started,
    }
    (args.output / "archive-verification.json").write_text(json.dumps(report, indent=2) + "\n")
    (args.output / "provider-artifact.json").write_text(json.dumps(artifact, indent=2) + "\n")
    print(json.dumps({key: value for key, value in report.items()
                      if key not in ("saved_sha256", "run_member_sha256")}, indent=2))
    return report


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--artifact-metadata", required=True, type=Path)
    parser.add_argument("--download-url-file", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("--run-id", required=True, type=int)
    parser.add_argument("--attempt", default=1, type=int)
    parser.add_argument("--proof-head", required=True)
    parser.add_argument("--checked-source", required=True)
    parser.add_argument("--abi", default="46bc52e7df9951794fac271d46a5013a")
    verify(parser.parse_args())
