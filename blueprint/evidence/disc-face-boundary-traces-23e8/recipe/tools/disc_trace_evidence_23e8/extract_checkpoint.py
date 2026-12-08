#!/usr/bin/env python3
"""Read one pinned successful Actions checkpoint and export its owned evidence.

Official GitHub API and artifact redirect only. The large outer ZIP and inner
TAR are streamed; the existing independently reviewed reader hashes the full
checkpoint inventory and keeps only the current raw run. No archived program
is executed, no cache is restored, and no Lean compiler is run here.
"""

import argparse
import hashlib
import io
import json
import os
from pathlib import Path
import re
import shutil
import struct
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile


def need(condition, message):
    if not condition:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def read(path):
    return json.loads(Path(path).read_bytes())


def write(path, value):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


def api_response(path, token):
    need(path.startswith("/repos/gexahedron/unit-vector-flows-lean/"), "Unexpected API repository")
    request = urllib.request.Request("https://api.github.com" + path, headers={
        "Authorization": "Bearer " + token,
        "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28",
        "User-Agent": "disc-trace-evidence-23e8"})
    try:
        return urllib.request.build_opener(NoRedirect).open(request, timeout=60)
    except urllib.error.HTTPError as error:
        if error.code in (301, 302, 303, 307, 308):
            return error
        raise ValueError(f"GitHub API request failed with status {error.code}") from None


def api_json(path, token):
    with api_response(path, token) as response:
        need(response.status == 200, "Expected a JSON API response")
        raw = response.read(8 * 1024**2 + 1)
        need(len(raw) <= 8 * 1024**2, "Oversize API JSON")
        return json.loads(raw)


def redirect_url(path, token):
    with api_response(path, token) as response:
        need(response.status in (301, 302, 303, 307, 308), "Expected official artifact/log redirect")
        url = response.headers.get("Location", "")
        need(urllib.parse.urlparse(url).scheme == "https", "Non-HTTPS provider redirect")
        return url


def unsigned_open(url, headers=None, method=None):
    # Never carry GitHub Authorization across the provider redirect.
    return urllib.request.urlopen(urllib.request.Request(url, method=method,
        headers={"Accept-Encoding": "identity", **(headers or {})}), timeout=90)


class RemoteRange(io.RawIOBase):
    """Only the bounded ZIP directory/header reads use HTTP ranges."""
    def __init__(self, url, size):
        self.url, self.size, self.position = url, size, 0
        self.bytes_read = 0

    def readable(self):
        return True

    def seekable(self):
        return True

    def tell(self):
        return self.position

    def seek(self, offset, whence=0):
        new = offset if whence == 0 else self.position + offset if whence == 1 else self.size + offset
        need(0 <= new <= self.size, "Out-of-bounds ZIP metadata seek")
        self.position = new
        return new

    def read(self, n=-1):
        n = self.size - self.position if n < 0 else min(n, self.size - self.position)
        need(n <= 1024**2, "ZIP metadata attempted an unbounded download")
        if n == 0:
            return b""
        first, last = self.position, self.position + n - 1
        with unsigned_open(self.url, {"Range": f"bytes={first}-{last}"}) as response:
            need(response.status == 206 and
                 response.headers.get("Content-Range") == f"bytes {first}-{last}/{self.size}",
                 "Provider did not honor the bounded metadata range")
            raw = response.read(n + 1)
        need(len(raw) == n, "Incomplete ZIP metadata range")
        self.position += n
        self.bytes_read += n
        return raw


class HashReader:
    def __init__(self, stream):
        self.stream, self.hash, self.size = stream, hashlib.sha256(), 0

    def read(self, n=-1):
        block = self.stream.read(n)
        self.hash.update(block)
        self.size += len(block)
        return block


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--config", type=Path, required=True)
    parser.add_argument("--review-pin", type=Path, required=True)
    parser.add_argument("--verifier", type=Path, required=True)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    config, pin = read(args.config), read(args.review_pin)
    for key in ("run_id", "attempt", "job_id", "artifact_id", "artifact_bytes", "inner_bytes", "inner_files"):
        need(type(config.get(key)) is int and config[key] > 0, f"Concrete positive pin required: {key}")
    for key in ("proof_source_commit", "tested_commit", "base_commit"):
        need(re.fullmatch(r"[0-9a-f]{40}", config.get(key, "")), f"Concrete commit pin required: {key}")
    for key in ("artifact_sha256", "inner_sha256"):
        need(re.fullmatch(r"[0-9a-f]{64}", config.get(key, "")), f"Concrete digest pin required: {key}")
    need(config["repository"] == pin["repository"] == "gexahedron/unit-vector-flows-lean", "Repository pin mismatch")
    need(pin["source_commit"] == config["proof_source_commit"], "Reviewed source pin mismatch")
    need(digest(args.verifier.read_bytes()) == pin["checker_sha256"], "Independent verifier changed after review")
    token = os.environ.get("GITHUB_TOKEN", "")
    need(token, "Read-only Actions token is required")
    prefix = "/repos/" + config["repository"]
    run = api_json(prefix + f"/actions/runs/{config['run_id']}", token)
    job = api_json(prefix + f"/actions/jobs/{config['job_id']}", token)
    artifact = api_json(prefix + f"/actions/artifacts/{config['artifact_id']}", token)
    need(run["status"] == "completed" and run["conclusion"] == "success" and
         run["run_attempt"] == config["attempt"] and run["head_sha"] == config["proof_source_commit"] and
         run["path"] == ".github/workflows/lean-ci.yml", "Common producer is not the pinned successful attempt")
    need(job["run_id"] == config["run_id"] and job["conclusion"] == "success" and
         job["status"] == "completed", "Pinned common job did not succeed")
    need(artifact["id"] == config["artifact_id"] and not artifact["expired"] and
         artifact["name"] == f"lean-checkpoint-{config['attempt']}" and
         artifact["size_in_bytes"] == config["artifact_bytes"] and
         artifact["digest"] == "sha256:" + config["artifact_sha256"] and
         artifact["workflow_run"]["id"] == config["run_id"], "Artifact API identity mismatch")
    need(not args.output.exists(), "Refusing to overwrite an existing extraction")
    private = args.output / "private"
    publication = args.output / "publication"
    private.mkdir(parents=True)
    publication.mkdir()
    write(private / "run.json", run)
    write(private / "job.json", job)
    write(private / "artifact.json", artifact)
    log_url = redirect_url(prefix + f"/actions/jobs/{config['job_id']}/logs", token)
    with unsigned_open(log_url) as response:
        job_log = response.read(32 * 1024**2 + 1)
    need(len(job_log) <= 32 * 1024**2, "Unexpectedly large common job log")
    (private / "job.log").write_bytes(job_log)
    # The verifier compares actual tested-tree files to the source/control pin.
    # Fetch only these immutable public objects; never check out archive sources.
    subprocess.run(["git", "fetch", "--no-tags", "--depth=1", "origin",
                    config["proof_source_commit"], config["tested_commit"], config["base_commit"]],
                   cwd=args.repo, check=True)
    archive_url = redirect_url(prefix + f"/actions/artifacts/{config['artifact_id']}/zip", token)
    with unsigned_open(archive_url, method="HEAD") as response:
        need(int(response.headers["Content-Length"]) == config["artifact_bytes"], "Provider ZIP size mismatch")
    remote = RemoteRange(archive_url, config["artifact_bytes"])
    with zipfile.ZipFile(remote) as zipped:
        entries = zipped.infolist()
        need(len(entries) == 2 and {i.filename for i in entries} == {"checkpoint.tar.gz", "checkpoint.sha256"},
             "Unexpected common artifact ZIP inventory")
        for info in entries:
            need(not info.flag_bits & 1 and info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED),
                 "Encrypted or unsupported ZIP member")
        checksum = zipped.getinfo("checkpoint.sha256")
        need(checksum.file_size <= 1024, "Oversize checkpoint checksum file")
        checksum_bytes = zipped.read(checksum)
        need(checksum_bytes.decode().split() == [config["inner_sha256"], "checkpoint.tar.gz"],
             "Original checksum file differs from authenticated common pack log")
        inner = zipped.getinfo("checkpoint.tar.gz")
        need(inner.file_size == config["inner_bytes"], "ZIP inner archive size differs from pack log")
        remote.seek(inner.header_offset)
        header = remote.read(30)
        fields = struct.unpack("<IHHHHHIIIHH", header)
        need(fields[0] == 0x04034B50 and fields[2] == inner.flag_bits and fields[3] == inner.compress_type,
             "ZIP central/local header mismatch")
        name, extra = fields[-2:]
        local_name = remote.read(name)
        need(local_name.decode("utf-8") == "checkpoint.tar.gz", "ZIP local filename mismatch")
        data_offset = inner.header_offset + 30 + name + extra
    command = [sys.executable, str(args.verifier.resolve()), "checkpoint",
               "--repo", str(args.repo.resolve()), "--pin", str(args.review_pin.resolve()),
               "--run", str((private / "run.json").resolve()), "--job", str((private / "job.json").resolve()),
               "--log", str((private / "job.log").resolve()),
               "--run-id", str(config["run_id"]), "--attempt", str(config["attempt"]),
               "--job-id", str(config["job_id"]), "--archive", "-",
               "--output", str((publication / "evidence-review.json").resolve())]
    child_env = {k: v for k, v in os.environ.items() if k not in ("GITHUB_TOKEN", "GH_TOKEN")}
    process = subprocess.Popen(command, stdin=subprocess.PIPE, env=child_env)
    inner_hash, inner_size = hashlib.sha256(), 0
    try:
        with unsigned_open(archive_url) as response:
            need(response.status == 200 and int(response.headers["Content-Length"]) == config["artifact_bytes"],
                 "Unexpected full ZIP response")
            stream = HashReader(response)
            while stream.size < data_offset:
                block = stream.read(min(1024**2, data_offset - stream.size))
                need(block, "Truncated ZIP prefix")
            # Stdlib ZipExtFile handles raw DEFLATE, length and CRC without a
            # seek or local ZIP file. Its upstream is already at the data offset.
            with zipfile.ZipExtFile(stream, "r", inner) as member:
                while block := member.read(1024**2):
                    inner_hash.update(block)
                    inner_size += len(block)
                    process.stdin.write(block)
            process.stdin.close()
            while stream.read(1024**2):
                pass
        need(inner_size == config["inner_bytes"] and inner_hash.hexdigest() == config["inner_sha256"],
             "Streamed original inner archive differs from common pack identity")
        need(stream.size == config["artifact_bytes"] and stream.hash.hexdigest() == config["artifact_sha256"],
             "Streamed complete ZIP differs from official artifact digest")
        need(process.wait() == 0, "Independent full-checkpoint verifier rejected the evidence")
    except BaseException:
        if process.poll() is None:
            process.terminate()
            process.wait(timeout=20)
        raise
    report = read(publication / "evidence-review.json")
    need(report["source_commit"] == config["proof_source_commit"] and
         report["tested_commit"] == config["tested_commit"] and
         report["checked_archive_files"] == config["inner_files"] + 1,
         "Verified source/inventory counts differ from fixed producer pins")
    shutil.copyfile(args.review_pin, publication / "review-pin.json")
    shutil.copyfile(args.config, publication / "producer-pins.json")
    entries = {}
    total = 0
    for path in sorted(publication.rglob("*")):
        if path.is_file():
            raw = path.read_bytes()
            name = path.relative_to(publication).as_posix()
            entries[name] = {"bytes": len(raw), "sha256": digest(raw)}
            total += len(raw)
    need(total <= 256 * 1024**2, "Bounded owned evidence exceeded 256 MiB")
    transport = {
        "schema": "disc-trace-checkpoint-transport-23e8/v1",
        "decision": "FULL_CHECKPOINT_VERIFIED_BOUNDED_OWNED_EXPORT",
        "producer": config, "full_zip_sha256": stream.hash.hexdigest(), "full_zip_bytes": stream.size,
        "inner_tar_sha256": inner_hash.hexdigest(), "inner_tar_bytes": inner_size,
        "metadata_range_bytes": remote.bytes_read, "retained_bytes": total,
        "retained_files": entries, "helper_script_sha256": digest(Path(__file__).read_bytes()),
        "independent_verifier_sha256": digest(args.verifier.read_bytes()),
        "helper_execution": {k: os.environ.get(k) for k in
            ("GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_WORKFLOW_SHA")},
        "scope": "The pinned hosted helper verified the complete original checkpoint. The independent receiver must verify every actual bounded exported byte locally. The inherited cache trust boundary and separate original-contract review are unchanged.",
        "signed_urls_retained": False}
    write(publication / "transport.json", transport)
    print(json.dumps({"decision": transport["decision"], "common_run": config["run_id"],
                      "full_zip_bytes": stream.size, "owned_export_bytes": total,
                      "owned_export_files": len(entries), "original_inventory_files": config["inner_files"]}))


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, zipfile.BadZipFile, subprocess.CalledProcessError) as error:
        # Exceptions from signed HTTP requests can contain URLs. Do not print
        # their object or traceback into a public Actions log.
        if isinstance(error, (urllib.error.HTTPError, urllib.error.URLError)):
            print("EVIDENCE_EXTRACTION_FAILED: provider HTTP transport error", file=sys.stderr)
        else:
            print(f"EVIDENCE_EXTRACTION_FAILED: {type(error).__name__}: {error}", file=sys.stderr)
        sys.exit(1)
