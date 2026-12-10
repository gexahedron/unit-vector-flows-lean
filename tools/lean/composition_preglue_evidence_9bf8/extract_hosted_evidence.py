#!/usr/bin/env python3
"""Select authenticated composition-preglue CI receipts without storing caches.

Inputs are the complete job transcript and GitHub REST run/artifact/commit JSON,
retrieved from the authenticated GitHub connector, plus its temporary ZIP URL.
The URL file is never copied into evidence. HTTP byte ranges and a sequential
inner gzip stream keep memory bounded. Only selected receipts, compressed logs
and optionally compressed owned outputs are written. No common controller,
cache, source, or acceptance gate is modified or invoked.

This is transport verification only. Original-contract and complete executed
type/body/axiom review remain separate requirements.
"""
from __future__ import annotations

import argparse
import gzip
import hashlib
import io
import json
from pathlib import Path, PurePosixPath
import re
import shutil
import tarfile
import time
import urllib.request
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/continuation-composition-preglue-20261210-9bf8"
PREFIX = "JainFirst.Unconditional.HomotopyCompositionPreglue."
MODULES = [PREFIX + x for x in ("Generic", "Tracks", "Selected", "Main", "Audit")]
OWNED = [PurePosixPath(*m.split(".")) for m in MODULES]
HEX256 = re.compile(r"[0-9a-f]{64}")
CHUNK = 1024 * 1024


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def read_input(path):
    if path.suffix == ".gz":
        with gzip.open(path, "rb") as stream:
            return stream.read()
    return path.read_bytes()


class HTTPRangeReader(io.RawIOBase):
    """Seekable remote ZIP transport with one open sequential range at a time."""

    def __init__(self, url):
        super().__init__()
        self.url = url
        self.position = 0
        self.response = None
        self.bytes_read = 0
        self.requests = 0
        with self.request(0, 0) as response:
            header = response.headers.get("Content-Range", "")
            match = re.fullmatch(r"bytes 0-0/([0-9]+)", header)
            require(response.status == 206 and match, "Server must support byte ranges")
            self.length = int(match.group(1))
            self.etag = response.headers.get("ETag")
            require(response.read(2) == b"P", "Expected ZIP local-header prefix")
            self.bytes_read += 1

    def request(self, start, end):
        headers = {"Range": f"bytes={start}-{end}", "Accept-Encoding": "identity"}
        if getattr(self, "etag", None):
            headers["If-Match"] = self.etag
        self.requests += 1
        return urllib.request.urlopen(
            urllib.request.Request(self.url, headers=headers), timeout=45)

    def readable(self):
        return True

    def seekable(self):
        return True

    def tell(self):
        return self.position

    def seek(self, offset, whence=io.SEEK_SET):
        target = (offset if whence == io.SEEK_SET else
                  self.position + offset if whence == io.SEEK_CUR else
                  self.length + offset if whence == io.SEEK_END else None)
        require(target is not None and 0 <= target <= self.length, "Invalid remote seek")
        if target != self.position and self.response is not None:
            self.response.close()
            self.response = None
        self.position = target
        return target

    def read(self, size=-1):
        if size < 0:
            size = self.length - self.position
        size = min(size, self.length - self.position)
        require(size <= 64 * CHUNK, "Unexpected large nonstreaming remote read")
        if not size:
            return b""
        if self.response is None:
            self.response = self.request(self.position, self.length - 1)
            require(self.response.status == 206, "Byte range request was ignored")
            require(self.response.headers.get("Content-Range") ==
                    f"bytes {self.position}-{self.length - 1}/{self.length}",
                    "Remote ZIP length/range changed")
            require(not self.etag or self.response.headers.get("ETag") == self.etag,
                    "Remote ZIP entity changed")
        data = self.response.read(size)
        require(data, "Remote ZIP ended prematurely")
        self.position += len(data)
        self.bytes_read += len(data)
        return data

    def readinto(self, buffer):
        data = self.read(len(buffer))
        buffer[:len(data)] = data
        return len(data)

    def close(self):
        if self.response is not None:
            self.response.close()
        super().close()


class HashReader:
    def __init__(self, stream):
        self.stream = stream
        self.digest = hashlib.sha256()
        self.count = 0
        self.last_report = time.monotonic()

    def read(self, size=-1):
        data = self.stream.read(CHUNK if size < 0 else size)
        self.digest.update(data)
        self.count += len(data)
        if time.monotonic() - self.last_report > 30:
            print(json.dumps({"streamed_checkpoint_bytes": self.count}), flush=True)
            self.last_report = time.monotonic()
        return data


class QuotaSink:
    def __init__(self, stream, quota):
        self.stream, self.quota = stream, quota

    def write(self, data):
        require(self.quota["used"] + len(data) <= self.quota["limit"],
                "Selected evidence exceeded the explicit disk budget")
        written = self.stream.write(data)
        self.quota["used"] += written
        return written

    def flush(self):
        return self.stream.flush()

    def tell(self):
        return self.stream.tell()


def safe_name(name):
    path = PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts and
            path.as_posix() == name and "\\" not in name, "Unsafe archive member")
    return path


def retained_kind(name, with_outputs):
    path = safe_name(name)
    parts = path.parts
    if len(parts) < 3 or parts[0] != "runs" or not parts[1].isdigit():
        return None
    if len(parts) == 3 and path.suffix == ".json":
        return "json"
    if len(parts) == 4 and parts[2] == "logs" and parts[3] in {
            "incremental.log", "fresh-driver.log", *(m + ".log" for m in MODULES)}:
        return "gzip"
    if parts[2] == "strict" and with_outputs:
        relative = PurePosixPath(*parts[3:])
        if any(relative.parent == p.parent and relative.name.startswith(p.name + ".")
               for p in OWNED):
            return "gzip"
    return None


def write_member(destination, name, stream, size, kind, quota):
    stored_name = name + (".gz" if kind == "gzip" else "")
    target = destination.joinpath(*safe_name(stored_name).parts)
    target.parent.mkdir(parents=True, exist_ok=True)
    digest, received = hashlib.sha256(), 0
    with target.open("xb") as raw:
        sink = QuotaSink(raw, quota)
        writer = gzip.GzipFile(filename="", mode="wb", fileobj=sink, mtime=0) \
            if kind == "gzip" else sink
        try:
            while data := stream.read(CHUNK):
                received += len(data)
                require(received <= size, "Archive member exceeds its declared size")
                digest.update(data)
                writer.write(data)
        finally:
            if kind == "gzip":
                writer.close()
    require(received == size, "Archive member is truncated")
    with target.open("rb") as stored:
        stored_sha = hashlib.file_digest(stored, "sha256").hexdigest()
    return {"stored_path": stored_name, "bytes": received, "sha256": digest.hexdigest(),
            "stored_bytes": target.stat().st_size, "stored_sha256": stored_sha}


def log_facts(text):
    lines = text.splitlines()
    payloads = [re.sub(r"^\d{4}-\d\d-\d\dT[^ ]+ ", "", x) for x in lines]
    source = None
    packs = []
    zip_digests = []
    for i, line in enumerate(payloads):
        if "git log -1 --format=%H" in line and i + 1 < len(payloads):
            if re.fullmatch(r"[0-9a-f]{40}", payloads[i + 1].strip()):
                source = payloads[i + 1].strip()
        match = re.search(r"SHA256 digest of uploaded artifact zip is ([0-9a-f]{64})", line)
        if match:
            zip_digests.append(match.group(1))
        if line.startswith("{"):
            try:
                value = json.loads(line)
            except json.JSONDecodeError:
                continue
            if str(value.get("archive", "")).endswith("/.lean-ci/checkpoint.tar.gz"):
                packs.append(value)
    require(source and len(packs) == 1 and len(zip_digests) == 1,
            "Transcript must identify one checkout, checkpoint and uploaded ZIP digest")
    return source, packs[0], zip_digests[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    for name in ("url-file", "job-log", "run-json", "artifact-json", "commit-json", "output"):
        parser.add_argument("--" + name, type=Path, required=True)
    parser.add_argument("--expected-head", required=True)
    parser.add_argument("--expected-attempt", type=int, required=True)
    parser.add_argument("--max-save-mib", type=int, default=64)
    parser.add_argument("--include-owned-outputs", action="store_true")
    args = parser.parse_args()
    require(not args.output.exists(), "Use a new empty extraction destination")
    require(args.max_save_mib > 0, "Disk budget must be positive")
    require(args.expected_attempt > 0, "Expected attempt must be positive")
    require(re.fullmatch(r"[0-9a-f]{40}", args.expected_head), "Expected head must be exact")
    input_bytes = {name: read_input(getattr(args, name)) for name in
                   ("job_log", "run_json", "artifact_json", "commit_json")}
    run, artifact, commit = (json.loads(input_bytes[name]) for name in
                             ("run_json", "artifact_json", "commit_json"))
    source, pack, zip_digest = log_facts(input_bytes["job_log"].decode("utf-8"))
    require(run["run_attempt"] == args.expected_attempt, "Unexpected source run attempt")
    require(run["repository"]["full_name"] == REPO and
            run["head_repository"]["full_name"] == REPO and
            run["path"] == ".github/workflows/lean-ci.yml" and run["event"] == "pull_request" and
            run["head_branch"] == BRANCH and run["head_sha"] == args.expected_head and
            run["status"] == "completed", "Unexpected or unfinished source run")
    require(commit["sha"] == source and len(commit["parents"]) == 2 and
            commit["parents"][1]["sha"] == args.expected_head,
            "Checkout is not the expected two-parent PR integration")
    require(artifact["workflow_run"]["id"] == run["id"] and
            artifact["workflow_run"]["head_sha"] == args.expected_head and not artifact["expired"] and
            artifact["name"] == f"lean-checkpoint-{run['run_attempt']}",
            "Artifact does not belong to this exact run attempt")
    require(artifact.get("digest") == "sha256:" + zip_digest,
            "GitHub artifact metadata and job ZIP digest differ")
    require(HEX256.fullmatch(pack["sha256"]), "Invalid checkpoint digest")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    available = shutil.disk_usage(args.output.parent).free - 32 * CHUNK
    quota = {"limit": min(args.max_save_mib * CHUNK, available), "used": 0}
    require(quota["limit"] >= CHUNK, "Insufficient measured capacity for selected evidence")
    args.output.mkdir()
    (args.output / "INCOMPLETE").write_text("Transport verification has not completed.\n")
    retained = {}
    for key, data in input_bytes.items():
        name = "provenance/" + key.replace("_", "-") + (".log" if key == "job_log" else ".json")
        retained[name] = write_member(args.output, name, io.BytesIO(data), len(data),
                                     "gzip" if key == "job_log" else "json", quota)
    script = Path(__file__).read_bytes()
    retained["extract_hosted_evidence.py"] = write_member(
        args.output, "extract_hosted_evidence.py", io.BytesIO(script), len(script), "json", quota)
    url = args.url_file.read_text().strip()
    require(url.startswith("https://"), "Remote artifact must use HTTPS")
    seen, member_bytes = set(), 0
    with HTTPRangeReader(url) as remote, zipfile.ZipFile(remote) as archive:
        require(remote.length == artifact["size_in_bytes"], "Remote artifact size differs")
        names = archive.namelist()
        require(len(names) == len(set(names)) == 2, "Unexpected artifact ZIP inventory")
        checkpoint = next((x for x in names if PurePosixPath(x).name == "checkpoint.tar.gz"), None)
        checksum = next((x for x in names if PurePosixPath(x).name == "checkpoint.sha256"), None)
        require(checkpoint and checksum, "Checkpoint or checksum file missing")
        require(archive.getinfo(checksum).file_size <= 1024, "Oversized checksum file")
        checksum_bytes = archive.read(checksum)
        checksum_match = re.fullmatch(rb"([0-9a-f]{64})  checkpoint\.tar\.gz\n?", checksum_bytes)
        require(checksum_match and checksum_match.group(1).decode() == pack["sha256"],
                "Checkpoint checksum file differs from authenticated job transcript")
        require(archive.getinfo(checkpoint).file_size == pack["bytes"],
                "Checkpoint size differs from authenticated job transcript")
        retained["checkpoint.sha256"] = write_member(
            args.output, "checkpoint.sha256", io.BytesIO(checksum_bytes),
            len(checksum_bytes), "json", quota)
        with archive.open(checkpoint) as zipped:
            hashed = HashReader(zipped)
            with tarfile.open(fileobj=hashed, mode="r|gz") as tar:
                iterator = iter(tar)
                first = next(iterator)
                require(first.name == "checkpoint.json" and first.isfile() and
                        first.size <= 64 * CHUNK, "Checkpoint metadata must be first and bounded")
                marker_bytes = tar.extractfile(first).read()
                metadata = json.loads(marker_bytes)
                expected = metadata["files_sha256"]
                require(isinstance(expected, dict) and "checkpoint.json" not in expected and
                        all(HEX256.fullmatch(v) for v in expected.values()),
                        "Invalid checkpoint file inventory")
                producer = metadata["producer"]
                require(metadata["source_commit"] == source and
                        producer["GITHUB_REPOSITORY"] == REPO and
                        producer["GITHUB_RUN_ID"] == str(run["id"]) and
                        producer["GITHUB_RUN_ATTEMPT"] == str(run["run_attempt"]) and
                        producer["GITHUB_SHA"] == source and
                        producer["GITHUB_EVENT_NAME"] == "pull_request",
                        "Checkpoint producer does not match authenticated run/checkout")
                retained["checkpoint.json"] = write_member(
                    args.output, "checkpoint.json", io.BytesIO(marker_bytes),
                    len(marker_bytes), "json", quota)
                for member in iterator:
                    path = safe_name(member.name)
                    require(member.isfile() and member.name not in seen and
                            member.name in expected and path.parts[0] in ("cache", "runs"),
                            "Unexpected, duplicate or unsafe checkpoint member")
                    seen.add(member.name)
                    member_bytes += member.size
                    require(member_bytes <= 64 * 1024**3, "Checkpoint exceeds unpacked budget")
                    kind = retained_kind(member.name, args.include_owned_outputs)
                    if kind:
                        result = write_member(args.output, member.name, tar.extractfile(member),
                                              member.size, kind, quota)
                        require(result["sha256"] == expected[member.name],
                                "Retained member differs from checkpoint inventory")
                        retained[member.name] = result
            while hashed.read(CHUNK):
                pass
            require(hashed.count == pack["bytes"] and hashed.digest.hexdigest() == pack["sha256"],
                    "Complete inner checkpoint hash/size mismatch")
        require(seen == set(expected) and len(expected) == pack["files"],
                "Complete archive inventory differs from authenticated checkpoint")
        transport = {"range_requests": remote.requests, "remote_bytes_read": remote.bytes_read}
    plans = [p for p in retained if p.startswith("runs/") and p.endswith("/plan.json")]
    require(len(plans) == 1, "Expected exactly one saved standard-controller run")
    run_root = PurePosixPath(plans[0]).parent
    plan = json.loads((args.output / plans[0]).read_text())
    require(plan["source_commit"] == source and plan["roots"] == sorted(MODULES) and
            plan["audits"] == [PREFIX + "Audit"], "Controller plan differs from owned scope")
    summary_path = run_root / "summary.json"
    summary = json.loads(args.output.joinpath(*summary_path.parts).read_text())
    require(summary["plan"] == plan and summary["identity"] == metadata["identity"],
            "Summary, plan and checkpoint identities differ")
    manifest = {
        "schema": "composition-preglue-selected-hosted-evidence-9bf8/v1",
        "acceptance": "transport-integrity-only-independent-compiler-and-contract-review-required",
        "repository": REPO, "run_id": run["id"], "attempt": run["run_attempt"],
        "head_sha": args.expected_head, "integration_sha": source,
        "artifact_id": artifact["id"], "artifact_bytes": artifact["size_in_bytes"],
        "artifact_zip_sha256_from_api_and_log": zip_digest,
        "artifact_zip_digest_recomputed": False,
        "checkpoint_sha256_verified": pack["sha256"], "checkpoint_bytes": pack["bytes"],
        "checkpoint_members_verified_by_inventory": len(expected),
        "discarded_cache_member_hashes_individually_recomputed": False,
        "complete_checkpoint_digest_authenticated": True,
        "owned_roots": sorted(MODULES), "build_status": summary["status"],
        "strict_results_present": str(run_root / "strict-results.json") in retained,
        "strict_inherited_present": str(run_root / "strict-inherited.json") in retained,
        "source_sha256": {m: plan["source_sha256"][m] for m in MODULES},
        "owned_outputs_requested": args.include_owned_outputs,
        "saved_file_inventory": retained, "saved_bytes": quota["used"], **transport,
    }
    encoded = (json.dumps(manifest, indent=2, sort_keys=True) + "\n").encode()
    write_member(args.output, "extraction.json", io.BytesIO(encoded), len(encoded), "json", quota)
    (args.output / "INCOMPLETE").unlink()
    print(json.dumps({"output": str(args.output), "saved_bytes": quota["used"],
                      "run_id": run["id"], "build_status": summary["status"],
                      "checkpoint_sha256_verified": pack["sha256"],
                      "acceptance": manifest["acceptance"]}), flush=True)


if __name__ == "__main__":
    main()
