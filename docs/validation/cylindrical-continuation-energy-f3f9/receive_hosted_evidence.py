#!/usr/bin/env python3
"""Receive one original successful energy packet and emit lossless text for review.

This is an evidence transport, not a Lean build or mathematical acceptance.
The two reviewed verification/extraction tools are used without modification.
Originals remain Actions artifacts under the repository's access controls.
"""
from __future__ import annotations
import base64
import datetime as dt
import gzip
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import stat
import struct
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
BASE = "a28a9a0d9208e82a3b438a48ca3500458aa3a452"
PROOF = "a28a9a0d9208e82a3b438a48ca3500458aa3a452"
RUN, ATTEMPT, JOB = 48502473923, 1, 148999926128
PRODUCER_BRANCH = "astra/cylindrical-continuation-energy-20261210-f3f9"
PRODUCER_WORKFLOW = ".github/workflows/cylindrical-continuation-energy-f3f9.yml"
RECEIVER_BRANCH = "astra/energy-evidence-receive-f3f9"
RECEIVER_WORKFLOW = ".github/workflows/cylindrical-continuation-energy-receiver-f3f9.yml"
DIRECTORY = "docs/validation/cylindrical-continuation-energy-f3f9/"
SOURCE = DIRECTORY + "receive_hosted_evidence.py"
VERIFIER = DIRECTORY + "verify_evidence.py"
EXTRACTOR = DIRECTORY + "extract_audit_review.py"
PINS = {
    VERIFIER: "a63e9d30d395a1c856a739761a1e427ba1dc8407fc4c5a27c2293296689aa1a4",
    EXTRACTOR: "e650c45b814417d7293652c2f0ff5aeb07efec018d8184bf3fd35d4130fb1ad8",
    PRODUCER_WORKFLOW: "22b613532a9a300d9261959754cf0b2a416131417c15daca60376e3cc4aea434",
    "docs/validation/continuation-breaking-value-uniqueness-573d/lean_expr_dag_v1.py":
        "8bd6e5cc13519f7c84118eaf1fb8856ab5dee2ce3115c0090707b62288e433ab",
}
ARTIFACT_NAME = f"cylindrical-continuation-energy-f3f9-{RUN}-{ATTEMPT}"
MAX_PROVIDER = 4 * 1024**2
MAX_ZIP, MAX_UNPACKED, MAX_FILE = 512 * 1024**2, 2 * 1024**3, 512 * 1024**2
MAX_MEMBERS, MAX_TEXT, MAX_CAPSULE, FRAME_BYTES = 256, 32 * 1024**2, 64 * 1024**2, 4096
PREFIX = "CYLINDRICAL_ENERGY_CAPSULE_"


def need(ok, code):
    if not ok:
        raise ValueError(code)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def identity(raw):
    return {"bytes": len(raw), "sha256": sha(raw),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def read(path, limit):
    need(path.is_file() and not path.is_symlink() and stat.S_ISREG(path.stat().st_mode)
         and path.stat().st_size <= limit, "FILE_BOUND_OR_KIND")
    raw = path.read_bytes()
    need(len(raw) <= limit, "FILE_CHANGED_SIZE")
    return raw


def write(path, raw):
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as stream:
        stream.write(raw)


def canonical(value):
    return (json.dumps(value, ensure_ascii=True, allow_nan=False,
                       sort_keys=True, separators=(",", ":")) + "\n").encode("ascii")


def git(repo, *args):
    return subprocess.check_output(["git", *args], cwd=repo)


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None


OPENER = urllib.request.build_opener(NoRedirect)


def api(path, destination, token, parse):
    need(path.startswith("/repos/" + REPO + "/"), "API_SCOPE")
    request = urllib.request.Request("https://api.github.com" + path, headers={
        "Authorization": "Bearer " + token, "Accept": "application/vnd.github+json",
        "X-GitHub-Api-Version": "2022-11-28"})
    with OPENER.open(request, timeout=30) as response:
        need(response.status == 200, "API_STATUS")
        raw = response.read(MAX_PROVIDER + 1)
    need(len(raw) <= MAX_PROVIDER, "PROVIDER_BOUND")
    value = parse(raw)
    write(destination, raw)
    return value


def safe_redirect(location):
    url = urllib.parse.urlsplit(location)
    need(url.scheme == "https" and url.username is None and url.password is None
         and url.port in (None, 443) and not url.fragment, "DOWNLOAD_REDIRECT_SCHEME")
    host = url.hostname or ""
    need(re.fullmatch(r"[a-z0-9-]+\.blob\.core\.windows\.net", host) is not None
         or re.fullmatch(r"(?:[a-z0-9-]+\.)+actions\.githubusercontent\.com", host) is not None
         or host == "objects.githubusercontent.com", "DOWNLOAD_REDIRECT_HOST")
    return location


def download(artifact, token, destination):
    url = f"https://api.github.com/repos/{REPO}/actions/artifacts/{artifact['id']}/zip"
    for attempt in range(5):
        headers = {"Accept": "application/octet-stream"}
        if attempt == 0:
            headers["Authorization"] = "Bearer " + token
            headers["X-GitHub-Api-Version"] = "2022-11-28"
        try:
            response = OPENER.open(urllib.request.Request(url, headers=headers), timeout=30)
        except urllib.error.HTTPError as error:
            need(error.code in (301, 302, 303, 307, 308), "DOWNLOAD_STATUS")
            url = safe_redirect(error.headers.get("Location", ""))
            error.close()
            continue
        with response, destination.open("xb") as output:
            need(response.status == 200, "DOWNLOAD_STATUS")
            digest, size = hashlib.sha256(), 0
            while chunk := response.read(1024 * 1024):
                size += len(chunk)
                need(size <= artifact["size_in_bytes"] <= MAX_ZIP, "DOWNLOAD_SIZE_BOUND")
                digest.update(chunk)
                output.write(chunk)
        need(size == artifact["size_in_bytes"] and
             "sha256:" + digest.hexdigest() == artifact["digest"], "ORIGINAL_ZIP_IDENTITY")
        return {"bytes": size, "sha256": digest.hexdigest()}
    raise ValueError("DOWNLOAD_REDIRECT_COUNT")


def zip_directory_bound(path):
    """Bound the directory before ZipFile allocates its member inventory."""
    size = path.stat().st_size
    need(22 <= size <= MAX_ZIP, "ZIP_SIZE_BOUND")
    with path.open("rb") as stream:
        tail_size = min(size, 65557)
        stream.seek(size - tail_size)
        tail = stream.read(tail_size)
        position = tail.rfind(b"PK\x05\x06")
        need(position >= 0 and position + 22 <= len(tail), "ZIP_END_RECORD")
        end = struct.unpack_from("<4s4H2LH", tail, position)
        need(position + 22 + end[7] == len(tail) and end[1] == end[2] == 0,
             "ZIP_END_OR_DISKS")
        count, directory_size, directory_offset = end[4], end[5], end[6]
        boundary = size - tail_size + position
        if boundary >= 20:
            stream.seek(boundary - 20)
            locator = stream.read(20)
            if locator.startswith(b"PK\x06\x07"):
                _, disk, offset, disks = struct.unpack("<4sLQL", locator)
                need(disk == 0 and disks == 1 and 0 <= offset <= boundary - 76,
                     "ZIP64_LOCATOR")
                stream.seek(offset)
                record = stream.read(56)
                need(len(record) == 56, "ZIP64_RECORD")
                z64 = struct.unpack("<4sQ2H2L4Q", record)
                need(z64[0] == b"PK\x06\x06" and 44 <= z64[1] <= 65536
                     and offset + 12 + z64[1] == boundary - 20
                     and z64[4] == z64[5] == 0 and z64[6] == z64[7], "ZIP64_DIRECTORY")
                count, directory_size, directory_offset, boundary = z64[7], z64[8], z64[9], offset
        need(0 < count <= MAX_MEMBERS and 0 <= directory_size <= 1024**2
             and 0 <= directory_offset and directory_offset + directory_size == boundary,
             "ZIP_DIRECTORY_BOUND")
        need(end[3] == end[4] and (end[4] == 65535 or end[4] == count)
             and (end[5] == 0xFFFFFFFF or end[5] == directory_size)
             and (end[6] == 0xFFFFFFFF or end[6] == directory_offset), "ZIP_DIRECTORY_COUNT")
    return count


def extract_zip(path, destination, relative_name):
    count = zip_directory_bound(path)
    destination.mkdir()
    with zipfile.ZipFile(path) as archive:
        entries = archive.infolist()
        need(len(entries) == count, "ZIP_MEMBER_COUNT")
        names, total = set(), 0
        for entry in entries:
            raw_name = entry.filename
            name = raw_name[:-1] if entry.is_dir() else raw_name
            relative_name(name)
            need(name != "." and name.isascii() and name.lower() not in names, "ZIP_PATH_ALIAS")
            names.add(name.lower())
            kind = stat.S_IFMT(entry.external_attr >> 16)
            need(not entry.flag_bits & 1 and entry.compress_type in
                 (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED)
                 and kind in ((0, stat.S_IFDIR) if entry.is_dir() else (0, stat.S_IFREG)),
                 "ZIP_MEMBER_KIND")
            need(0 <= entry.file_size <= MAX_FILE and entry.compress_size <= MAX_ZIP,
                 "ZIP_MEMBER_SIZE")
            total += entry.file_size
            need(total <= MAX_UNPACKED, "ZIP_UNPACKED_BOUND")
        for entry in entries:
            target = destination / entry.filename
            if entry.is_dir():
                target.mkdir(parents=True, exist_ok=True)
                continue
            target.parent.mkdir(parents=True, exist_ok=True)
            copied = 0
            with archive.open(entry) as source, target.open("xb") as output:
                while chunk := source.read(1024 * 1024):
                    copied += len(chunk)
                    need(copied <= entry.file_size, "ZIP_DECODED_SIZE")
                    output.write(chunk)
            need(copied == entry.file_size, "ZIP_DECODED_SIZE")


def emit(payload, binding):
    need(len(payload) <= MAX_CAPSULE and payload.isascii(), "CAPSULE_BOUND")
    frames = (len(payload) + FRAME_BYTES - 1) // FRAME_BYTES
    header = {"schema": "cylindrical-energy-capsule-frames-f3f9/v1",
              "encoding": "canonical-ascii-json", "payload_bytes": len(payload),
              "payload_sha256": sha(payload), "frames": frames, "frame_bytes": FRAME_BYTES,
              "producer_run": RUN, "producer_attempt": ATTEMPT, **binding}
    print(PREFIX + "BEGIN " + canonical(header).decode("ascii").rstrip("\n"), flush=True)
    for index in range(frames):
        offset = index * FRAME_BYTES
        block = payload[offset:offset + FRAME_BYTES]
        frame = {"index": index, "offset": offset, "bytes": len(block), "frames": frames,
                 "sha256": sha(block), "payload_sha256": header["payload_sha256"],
                 "data": block.decode("ascii")}
        print(PREFIX + "FRAME " + canonical(frame).decode("ascii").rstrip("\n"), flush=True)
    print(PREFIX + "END " + canonical(header).decode("ascii").rstrip("\n"), flush=True)


def main():
    sys.dont_write_bytecode = True
    repo = Path.cwd().resolve()
    source_commit = git(repo, "rev-parse", "HEAD").decode().strip()
    need(re.fullmatch("[0-9a-f]{40}", source_commit) and
         source_commit == os.environ.get("GITHUB_SHA") == os.environ.get("GITHUB_WORKFLOW_SHA")
         and os.environ.get("GITHUB_REPOSITORY") == REPO
         and os.environ.get("GITHUB_REF") == "refs/heads/" + RECEIVER_BRANCH
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_WORKFLOW_REF") ==
             REPO + "/" + RECEIVER_WORKFLOW + "@refs/heads/" + RECEIVER_BRANCH,
         "RECEIVER_CONTEXT")
    need(git(repo, "merge-base", BASE, source_commit).decode().strip() == BASE, "RECEIVER_BASE")
    own = read(repo / SOURCE, 128 * 1024)
    need(sha(own) == os.environ.get("RECEIVER_SOURCE_SHA256")
         and own == git(repo, "show", source_commit + ":" + SOURCE), "RECEIVER_SOURCE_PIN")
    for name, expected in PINS.items():
        raw = read(repo / name, 1024**2)
        need(sha(raw) == expected and raw == git(repo, "show", BASE + ":" + name),
             "UNCHANGED_REVIEWED_TOOL_PIN")
    spec = importlib.util.spec_from_file_location("energy_verifier_f3f9", repo / VERIFIER)
    need(spec is not None and spec.loader is not None, "VERIFIER_IMPORT")
    verifier = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(verifier)
    parse = verifier.parse_json
    work = repo / ".energy-receiver-f3f9"
    need(not work.exists() and not work.is_symlink(), "NEW_RECEIVER_DIRECTORY")
    work.mkdir()
    token = os.environ["GH_TOKEN"]
    run = api(f"/repos/{REPO}/actions/runs/{RUN}/attempts/{ATTEMPT}",
              work / "provider/run.json", token, parse)
    job = api(f"/repos/{REPO}/actions/jobs/{JOB}", work / "provider/job.json", token, parse)
    need(run["id"] == RUN and run["run_attempt"] == ATTEMPT and run["head_sha"] == PROOF
         and run["path"] == PRODUCER_WORKFLOW and run["head_branch"] == PRODUCER_BRANCH
         and run["event"] == "push" and run["status"] == "completed" and run["conclusion"] == "success"
         and run["repository"]["full_name"] == run["head_repository"]["full_name"] == REPO,
         "SUCCESSFUL_EXACT_PRODUCER")
    need(job["id"] == JOB and job["run_id"] == RUN and job["run_attempt"] == ATTEMPT
         and job["head_sha"] == PROOF and job["name"] == "check"
         and job["status"] == "completed" and job["conclusion"] == "success", "SUCCESSFUL_EXACT_JOB")
    for name in ("Verify the exact source and unchanged common controllers",
                 "Run the unchanged incremental and fresh owned-root checker",
                 "Preserve source-bound logs, receipts, and fresh owned outputs",
                 "Publish the original scoped evidence"):
        steps = [step for step in job["steps"] if step["name"] == name]
        need(len(steps) == 1 and steps[0]["status"] == "completed"
             and steps[0]["conclusion"] == "success", "REQUIRED_PRODUCER_STEP")
    listing = api(f"/repos/{REPO}/actions/runs/{RUN}/artifacts?per_page=100",
                  work / "provider/artifacts.json", token, parse)
    need(type(listing["artifacts"]) is list and len(listing["artifacts"]) ==
         listing["total_count"] <= 100, "COMPLETE_PROVIDER_ARTIFACT_LIST")
    matches = [a for a in listing["artifacts"] if a["name"] == ARTIFACT_NAME]
    need(len(matches) == 1, "UNIQUE_EXACT_ARTIFACT")
    selected = matches[0]
    need(type(selected["id"]) is int and 0 < selected["id"] < 2**53, "ARTIFACT_ID")
    artifact = api(f"/repos/{REPO}/actions/artifacts/{selected['id']}",
                   work / "provider/artifact.json", token, parse)
    for key in ("id", "name", "size_in_bytes", "digest", "expired", "workflow_run"):
        need(artifact[key] == selected[key], "ARTIFACT_PROVIDER_BINDING")
    origin = artifact["workflow_run"]
    need(artifact["name"] == ARTIFACT_NAME and artifact["expired"] is False
         and re.fullmatch("sha256:[0-9a-f]{64}", artifact["digest"])
         and type(artifact["size_in_bytes"]) is int and 0 < artifact["size_in_bytes"] <= MAX_ZIP
         and origin["id"] == RUN and origin["head_sha"] == PROOF
         and origin["head_branch"] == PRODUCER_BRANCH
         and origin["repository_id"] == origin["head_repository_id"] == run["repository"]["id"],
         "ARTIFACT_ORIGIN_OR_SIZE")
    instant = lambda s: dt.datetime.fromisoformat(s.replace("Z", "+00:00"))
    need(instant(job["started_at"]) <= instant(artifact["created_at"]) <=
         instant(job["completed_at"]) and instant(artifact["expires_at"]) > dt.datetime.now(dt.timezone.utc),
         "ARTIFACT_ATTEMPT_TIME")
    original = work / "original.zip"
    zip_identity = download(artifact, token, original)
    extracted = work / "original"
    extract_zip(original, extracted, verifier.relative_name)
    need(verifier.sha_file(original) == zip_identity["sha256"], "ORIGINAL_ZIP_CHANGED")
    report, review = work / "verification-report.json", work / "audit-review"
    commands = [
        [sys.executable, str(repo / VERIFIER), "--artifact-root", str(extracted),
         "--repo", str(repo), "--expected-source-commit", PROOF, "--output", str(report)],
        [sys.executable, str(repo / EXTRACTOR), "--artifact-root", str(extracted),
         "--verification-report", str(report), "--source-commit", PROOF, "--output-dir", str(review)],
    ]
    for index, command in enumerate(commands):
        (work / "logs").mkdir(exist_ok=True)
        with (work / f"logs/tool-{index}.stdout").open("xb") as stdout, \
             (work / f"logs/tool-{index}.stderr").open("xb") as stderr:
            result = subprocess.run(command, cwd=repo, stdout=stdout, stderr=stderr, check=False)
        need(result.returncode == 0, "REVIEWED_TOOL_FAILED")
    text_files = {}
    def add_text(name, raw):
        need(name not in text_files and len(raw) <= MAX_TEXT, "TEXT_FILE_BOUND_OR_DUPLICATE")
        content = raw.decode("utf-8", errors="strict")
        need(content.encode("utf-8") == raw, "LOSSLESS_UTF8")
        text_files[name] = {**identity(raw), "content": content}
    add_text("verification-report.json", read(report, MAX_TEXT))
    for name in ("audit-review-index.json", "required-public-types.json"):
        add_text("audit-review/" + name, read(review / name, MAX_TEXT))
    for name in ("complete-types.jsonl", "complete-definition-bodies.jsonl"):
        with gzip.open(review / (name + ".gz"), "rb") as stream:
            raw = stream.read(MAX_TEXT + 1)
        add_text("audit-review/" + name, raw)
    for name in ("inventory.json", "context.json", "plan.json", "latest.json",
                 "run/plan.json", "run/summary.json", "run/strict-results.json", "run/strict-inherited.json"):
        add_text("original/" + name, read(extracted / name, MAX_TEXT))
    for path in sorted((work / "provider").iterdir()):
        add_text("provider/" + path.name, read(path, MAX_PROVIDER))
    index = parse(read(review / "audit-review-index.json", MAX_TEXT))
    audit_gzip = read(review / "audit.log.gz", MAX_TEXT)
    need(identity(audit_gzip)["sha256"] == index["files"]["audit.log.gz"]["sha256"],
         "AUDIT_GZIP_BINDING")
    receiver_binding = {"receiver_commit": source_commit, "receiver_sha256": sha(own)}
    capsule = {
        "schema": "cylindrical-energy-lossless-review-capsule-f3f9/v1",
        "stage": "evidence-transport-for-independent-review",
        "mathematical_acceptance": False, "lean_compilation_performed": False,
        "source_commit": PROOF, "producer_run": RUN, "producer_attempt": ATTEMPT,
        "producer_job": JOB, "artifact_id": artifact["id"], "artifact_name": ARTIFACT_NAME,
        "original_zip": zip_identity, "receiver": receiver_binding,
        "reviewed_tools_sha256": PINS, "text_files": text_files,
        "raw_audit_gzip": {**identity(audit_gzip), "encoding": "gzip-base64",
            "filename": "", "mtime": 0, "uncompressed": index["original_audit_log"],
            "base64": base64.b64encode(audit_gzip).decode("ascii")},
        "limits": {"zip_bytes": MAX_ZIP, "unpacked_bytes": MAX_UNPACKED,
                   "members": MAX_MEMBERS, "text_file_bytes": MAX_TEXT, "capsule_bytes": MAX_CAPSULE},
        "scope": "Exact text and deterministic gzip from unchanged reviewed tools; no compiled facets in this capsule. "
                 "All original provider JSON and the original ZIP are retained as Actions artifacts under repository access controls. "
                 "Independent provider/frame readback and original mathematical contract review remain separate.",
    }
    payload = canonical(capsule)
    need(len(payload) <= MAX_CAPSULE, "CAPSULE_BOUND")
    for name, expected in PINS.items():
        need(sha(read(repo / name, 1024**2)) == expected, "REVIEWED_TOOL_CHANGED")
    need(read(repo / SOURCE, 128 * 1024) == own and verifier.sha_file(original) == zip_identity["sha256"],
         "RECEIVER_OR_ORIGINAL_CHANGED")
    write(work / "capsule.json", payload)
    emit(payload, receiver_binding)


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        code = str(error)
        if re.fullmatch("[A-Z0-9_]{1,80}", code) is None:
            code = "INPUT_OR_RUNTIME_ERROR"
        print(PREFIX + "REFUSED " + json.dumps({"mathematical_acceptance": False, "check": code}))
        sys.exit(1)
