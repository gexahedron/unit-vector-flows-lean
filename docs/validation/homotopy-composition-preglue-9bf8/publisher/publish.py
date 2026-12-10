#!/usr/bin/env python3
"""Verify a reviewed chunk bundle and create only unreferenced Git blobs.

This is artifact transport. It creates no refs, trees or commits and grants no
Lean, audit, mathematical, merge or blueprint-status acceptance.
"""
import base64
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import tarfile
import tempfile
import urllib.error
import urllib.request
import zlib

REPO = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/composition-publication-9bf8"
ACTION = "continuation-homotopies--composition-preglue"
ACCEPTANCE = "transport-only-no-mathematical-acceptance"
OPERATION = "create-unreferenced-git-blobs"
DIRECTORY = "tools/lean/composition_blob_publication_9bf8/"
WORKFLOW = ".github/workflows/composition-blob-publication-9bf8.yml"
CONFIG = "ci/lean/publication/composition-preglue-9bf8-target.json"
MANIFEST = "ci/lean/publication/composition-preglue-9bf8-manifest.json"
ROOT = Path(__file__).resolve().parents[3]
PINNED = {DIRECTORY + "publish.py", DIRECTORY + "test_publish.py", WORKFLOW}
PROTECTED = {"tools/lean/ci.py", "tools/lean/lean_gate.py", ".github/workflows/lean-ci.yml"}
DOCS = "docs/validation/homotopy-composition-preglue-9bf8/"
BLUEPRINT = {
    "blueprint/milestones.json",
    "blueprint/atomic/catalogue.json",
    "blueprint/evidence/complete-source-audit.json",
    "blueprint/dependency_graph.svg",
    "blueprint/index.html",
    "blueprint/frozen.json",
    "blueprint/frozen.lock.json",
    "blueprint/frozen_layout.json",
    "blueprint/atomic/history/homotopy-composition-preglue-9bf8-before.json",
}
CHUNK = 256 * 1024
MAX_CHUNKS = 256
MAX_BUNDLE = 64 * 1024 * 1024
MAX_TOTAL = 128 * 1024 * 1024
MAX_FILE = 64 * 1024 * 1024
MAX_FILES = 128
MAX_TAR = MAX_TOTAL + MAX_FILES * 1024 + 10240
HEX40 = re.compile(r"[0-9a-f]{40}\Z")
HEX64 = re.compile(r"[0-9a-f]{64}\Z")

def require(condition, message):
    if not condition:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob_id(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def unique_object(pairs):
    value = {}
    for key, item in pairs:
        require(key not in value, "Duplicate JSON key")
        value[key] = item
    return value

def parse_json(data):
    def invalid_constant(_):
        raise ValueError("Non-finite JSON number")
    return json.loads(data, object_pairs_hook=unique_object, parse_constant=invalid_constant)

def exact_keys(value, expected, label):
    require(isinstance(value, dict) and set(value) == set(expected), "Unexpected " + label + " fields")

def integer(value, low, high, label):
    require(type(value) is int and low <= value <= high, "Invalid " + label)

def payload_path(name):
    require(isinstance(name, str) and 1 <= len(name) <= 240 and
            re.fullmatch(r"[A-Za-z0-9._/-]+", name), "Invalid payload path")
    require(not name.startswith("/") and not name.endswith("/") and
            all(part not in ("", ".", "..", ".git") for part in name.split("/")),
            "Unsafe payload path")
    require(name in BLUEPRINT or name.startswith(DOCS), "Payload path outside exact allowlist")
    require(not name.lower().endswith(".lean"), "Lean source is not a publication payload")
    return name

def validate_manifest(value, proof_source):
    exact_keys(value, {"schema", "operation", "acceptance", "sourceContext", "bundle", "files"}, "manifest")
    require(value["schema"] == "composition-blob-publication-manifest-9bf8/v1" and
            value["operation"] == OPERATION and value["acceptance"] == ACCEPTANCE,
            "Unexpected manifest operation")
    require(value["sourceContext"] == {
        "action": ACTION, "proofSourceCommit": proof_source}, "Source context changed")
    bundle = value["bundle"]
    exact_keys(bundle, {"format", "bytes", "sha256", "chunks"}, "bundle")
    require(bundle["format"] == "gzip-ustar" and isinstance(bundle["sha256"], str) and
            HEX64.fullmatch(bundle["sha256"]), "Invalid bundle format/digest")
    integer(bundle["bytes"], 1, MAX_BUNDLE, "bundle size")
    require(isinstance(bundle["chunks"], list), "Chunks must be a list")
    integer(len(bundle["chunks"]), 1, MAX_CHUNKS, "chunk count")
    seen_chunks = set()
    for index, chunk in enumerate(bundle["chunks"]):
        exact_keys(chunk, {"index", "gitBlob", "bytes", "sha256"}, "chunk")
        require(type(chunk["index"]) is int and chunk["index"] == index, "Chunk order changed")
        require(isinstance(chunk["gitBlob"], str) and HEX40.fullmatch(chunk["gitBlob"]) and
                isinstance(chunk["sha256"], str) and HEX64.fullmatch(chunk["sha256"]),
                "Invalid chunk identity")
        require(chunk["gitBlob"] not in seen_chunks, "Duplicate chunk blob")
        seen_chunks.add(chunk["gitBlob"])
        integer(chunk["bytes"], 1, CHUNK, "chunk size")
    require(sum(c["bytes"] for c in bundle["chunks"]) == bundle["bytes"], "Chunk sizes do not sum to bundle")
    require(isinstance(value["files"], list), "Files must be a list")
    integer(len(value["files"]), 1, MAX_FILES, "file count")
    records = {}
    for record in value["files"]:
        exact_keys(record, {"path", "bytes", "sha256", "gitBlob"}, "file")
        name = payload_path(record["path"])
        require(name not in records, "Duplicate manifest path")
        integer(record["bytes"], 0, MAX_FILE, "file size")
        require(isinstance(record["sha256"], str) and HEX64.fullmatch(record["sha256"]) and
                isinstance(record["gitBlob"], str) and HEX40.fullmatch(record["gitBlob"]),
                "Invalid file identity")
        records[name] = record
    require(sum(r["bytes"] for r in records.values()) <= MAX_TOTAL, "Total payload exceeds budget")
    return records

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, *_args, **_kwargs):
        return None

class GitHubBlobs:
    def __init__(self, token):
        require(isinstance(token, str) and token, "Missing GitHub token")
        self.token = token
        self.opener = urllib.request.build_opener(NoRedirect())

    def request(self, method, suffix, body=None, limit=2 * CHUNK):
        require((method == "GET" and re.fullmatch(r"/git/blobs/[0-9a-f]{40}", suffix) and body is None)
                or (method == "POST" and suffix == "/git/blobs" and isinstance(body, dict)),
                "Only same-repository Git-blob endpoints are allowed")
        request = urllib.request.Request(
            "https://api.github.com/repos/" + REPO + suffix,
            data=None if body is None else json.dumps(body).encode(),
            method=method,
            headers={"Authorization": "Bearer " + self.token,
                     "Accept": "application/vnd.github+json",
                     "X-GitHub-Api-Version": "2022-11-28",
                     "Content-Type": "application/json",
                     "User-Agent": "composition-blob-publication-9bf8"})
        try:
            with self.opener.open(request, timeout=45) as response:
                data = response.read(limit + 1)
        except urllib.error.HTTPError as error:
            raise RuntimeError("GitHub blob API returned HTTP " + str(error.code)) from None
        except urllib.error.URLError:
            raise RuntimeError("GitHub blob API transport failed") from None
        require(len(data) <= limit, "GitHub response exceeds budget")
        return parse_json(data)

    def get_blob(self, expected):
        value = self.request("GET", "/git/blobs/" + expected)
        require(value["sha"] == expected and value["encoding"] == "base64", "GitHub chunk identity differs")
        integer(value["size"], 1, CHUNK, "GitHub chunk size")
        encoded = re.sub(r"[ \t\r\n]", "", value["content"]).encode("ascii")
        data = base64.b64decode(encoded, validate=True)
        require(len(data) == value["size"] and blob_id(data) == expected, "GitHub chunk body differs")
        return data

    def create_blob(self, data):
        require(len(data) <= MAX_FILE, "Blob creation exceeds file budget")
        value = self.request("POST", "/git/blobs",
            {"encoding": "base64", "content": base64.b64encode(data).decode("ascii")})
        require(value.get("sha") == blob_id(data), "Created Git blob identity differs")
        return value["sha"]

def download_bundle(manifest, github, target):
    digest = hashlib.sha256()
    count = 0
    with target.open("xb") as output:
        for record in manifest["bundle"]["chunks"]:
            data = github.get_blob(record["gitBlob"])
            require(len(data) == record["bytes"] and sha(data) == record["sha256"] and
                    blob_id(data) == record["gitBlob"], "Chunk body differs from manifest")
            output.write(data)
            digest.update(data)
            count += len(data)
            require(count <= MAX_BUNDLE, "Downloaded bundle exceeds budget")
    require(count == manifest["bundle"]["bytes"] and
            digest.hexdigest() == manifest["bundle"]["sha256"], "Complete bundle identity differs")

def decompress_bundle(source, target):
    decoder = zlib.decompressobj(wbits=31)
    total = 0
    with source.open("rb") as origin, target.open("xb") as output:
        while incoming := origin.read(CHUNK):
            require(not decoder.eof, "Trailing compressed data is forbidden")
            while incoming:
                data = decoder.decompress(incoming, CHUNK)
                incoming = decoder.unconsumed_tail
                require(not decoder.unused_data, "Concatenated/trailing gzip data is forbidden")
                total += len(data)
                require(total <= MAX_TAR, "Decompressed archive exceeds budget")
                output.write(data)
        require(decoder.eof and not decoder.unused_data, "Truncated gzip bundle")
    return total

def exact_read(stream, count):
    data = stream.read(count)
    require(len(data) == count, "Truncated tar data")
    return data

def verify_tar(source, records, private):
    """Use the standard header parser but require one strict USTAR stream."""
    staged = {}
    with source.open("rb") as archive:
        while True:
            header = exact_read(archive, 512)
            if header == b"\0" * 512:
                require(exact_read(archive, 512) == b"\0" * 512, "Tar needs two zero end blocks")
                while tail := archive.read(CHUNK):
                    require(not any(tail), "Nonzero trailing tar data is forbidden")
                break
            require(header[257:263] == b"ustar\0" and header[263:265] == b"00",
                    "Only strict USTAR headers are allowed")
            info = tarfile.TarInfo.frombuf(header, encoding="utf-8", errors="strict")
            require(info.type in (tarfile.REGTYPE, tarfile.AREGTYPE) and not info.linkname,
                    "Archive links/directories/extensions are forbidden")
            name = payload_path(info.name)
            require(name in records, "Unlisted archive path")
            require(name not in staged, "Duplicate archive path")
            require(len(staged) < MAX_FILES, "Archive file count exceeds budget")
            record = records[name]
            require(info.size == record["bytes"], "Archive size differs from manifest")
            destination = private / ("payload-" + str(len(staged)))
            h256 = hashlib.sha256()
            hblob = hashlib.sha1(b"blob " + str(info.size).encode() + b"\0")
            remaining = info.size
            with destination.open("xb") as output:
                while remaining:
                    data = exact_read(archive, min(remaining, CHUNK))
                    output.write(data)
                    h256.update(data)
                    hblob.update(data)
                    remaining -= len(data)
            padding = exact_read(archive, (-info.size) % 512)
            require(not any(padding), "Nonzero tar file padding is forbidden")
            require(h256.hexdigest() == record["sha256"] and
                    hblob.hexdigest() == record["gitBlob"], "Payload file identity differs")
            staged[name] = destination
    require(set(staged) == set(records), "Archive does not contain exactly the listed files")
    return staged

def prepare(manifest, proof_source, github, private):
    records = validate_manifest(manifest, proof_source)
    bundle, unpacked = private / "bundle.tar.gz", private / "bundle.tar"
    download_bundle(manifest, github, bundle)
    decompress_bundle(bundle, unpacked)
    return records, verify_tar(unpacked, records, private)

def create_verified(records, staged, github, progress):
    result = {}
    for name in sorted(records):
        data = staged[name].read_bytes()
        record = records[name]
        require(len(data) == record["bytes"] and sha(data) == record["sha256"] and
                blob_id(data) == record["gitBlob"], "Verified staging file changed")
        actual = github.create_blob(data)
        require(actual == record["gitBlob"], "Created blob differs from reviewed file")
        result[name] = {"gitBlob": actual, "sha256": record["sha256"], "bytes": record["bytes"]}
        progress(result)
    return result

def committed_bytes(relative, head, limit):
    path = ROOT / relative
    require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(ROOT),
            "Control path must be a regular repository file")
    data = path.read_bytes()
    require(len(data) <= limit, "Control file exceeds budget")
    committed = subprocess.check_output(["git", "show", head + ":" + relative], cwd=ROOT)
    require(data == committed, "Uncommitted control or manifest bytes")
    return data

def verify_self(configuration):
    exact_keys(configuration, {"schema", "enabled", "proofSourceCommit", "manifestSha256",
                              "pinnedFiles", "protectedControls"}, "configuration")
    require(configuration["schema"] == "composition-blob-publication-target-9bf8/v1",
            "Unexpected configuration schema")
    require(configuration["enabled"] is True, "Publication configuration is disabled")
    require(isinstance(configuration["proofSourceCommit"], str) and
            HEX40.fullmatch(configuration["proofSourceCommit"]) and
            isinstance(configuration["manifestSha256"], str) and
            HEX64.fullmatch(configuration["manifestSha256"]), "Invalid reviewed configuration pins")
    require(os.environ.get("GITHUB_REPOSITORY") == REPO and
            os.environ.get("GITHUB_EVENT_NAME") == "push" and
            os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH and
            os.environ.get("GITHUB_WORKFLOW_REF") == REPO + "/" + WORKFLOW + "@refs/heads/" + BRANCH,
            "Unexpected repository, event, branch or workflow")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=ROOT, text=True).strip()
    require(head == os.environ.get("GITHUB_SHA") == os.environ.get("GITHUB_WORKFLOW_SHA"),
            "Workflow and checkout identities differ")
    require(set(configuration["pinnedFiles"]) == PINNED and
            set(configuration["protectedControls"]) == PROTECTED, "Unexpected control inventory")
    for relative, expected in {
            **configuration["pinnedFiles"], **configuration["protectedControls"]}.items():
        require(isinstance(expected, str) and HEX64.fullmatch(expected) and
                sha(committed_bytes(relative, head, 2 * CHUNK)) == expected,
                "Reviewed source/control hash differs: " + relative)
    committed_bytes(CONFIG, head, CHUNK)
    manifest_bytes = committed_bytes(MANIFEST, head, CHUNK)
    require(sha(manifest_bytes) == configuration["manifestSha256"], "Reviewed manifest hash differs")
    return head, manifest_bytes

def write_json(path, value):
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")

def main():
    config_path = ROOT / CONFIG
    require(config_path.is_file() and not config_path.is_symlink() and
            config_path.resolve().is_relative_to(ROOT), "Configuration must be a regular repository file")
    raw_config = config_path.read_bytes()
    require(len(raw_config) <= CHUNK, "Configuration exceeds budget")
    configuration = parse_json(raw_config)
    head, manifest_bytes = verify_self(configuration)
    manifest = parse_json(manifest_bytes)
    state = ROOT / ".composition-publication-9bf8"
    require(not state.exists(), "Use a fresh publication state directory")
    state.mkdir(mode=0o700)
    receipts = state / "receipt"
    receipts.mkdir()
    incomplete = receipts / "INCOMPLETE"
    incomplete.write_text("Transport-only blob creation has not completed. No refs/trees/commits are created.\n")
    identity = {
        "schema": "composition-blob-publication-receipt-9bf8/v1",
        "operation": OPERATION, "acceptance": ACCEPTANCE,
        "repository": REPO, "sourceContext": manifest["sourceContext"],
        "publisherCommit": head, "configurationSha256": sha(raw_config),
        "manifestSha256": sha(manifest_bytes), "bundleSha256": manifest["bundle"]["sha256"],
        "producer": {key: os.environ.get(key) for key in (
            "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA",
            "GITHUB_WORKFLOW_SHA", "GITHUB_REF", "GITHUB_EVENT_NAME")},
        "refsCreated": False, "treesCreated": False, "commitsCreated": False,
        "payloadAllowlist": sorted(BLUEPRINT), "documentationPrefix": DOCS,
        "pinnedFiles": configuration["pinnedFiles"],
        "protectedControls": configuration["protectedControls"],
    }
    github = GitHubBlobs(os.environ.get("GITHUB_TOKEN"))
    def progress(files):
        write_json(receipts / "progress.json", dict(identity, completed=False, files=files))
    with tempfile.TemporaryDirectory(prefix="private-", dir=state) as directory:
        records, staged = prepare(manifest, configuration["proofSourceCommit"], github, Path(directory))
        # No POST is reachable until the entire reviewed bundle and every file pass.
        write_json(receipts / "verified-manifest.json", manifest)
        progress({})
        result = create_verified(records, staged, github, progress)
    write_json(receipts / "result.json", dict(identity, completed=True, files=result))
    incomplete.unlink()
    print(json.dumps({"completed": True, "files": len(result),
                      "acceptance": ACCEPTANCE, "refsCreated": False,
                      "receipt": str(receipts / "result.json")}), flush=True)

if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print(type(error).__name__ + ": " + str(error), file=sys.stderr)
        raise SystemExit(1)
