#!/usr/bin/env python3
"""Transport one authenticated FAILED energy build; never accept a proof.

No Lean build, success verifier, or audit extractor is invoked. Exact raw ZIP,
provider metadata and every UTF-8 artifact member are retained losslessly.
Actions artifacts remain under the repository's access controls.
"""
from __future__ import annotations
import base64
import datetime as dt
import hashlib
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
BASE = "82165695cecfa51d5790fef7409f4095354d260d"
PROOF = "9bb0df52805218ebd31d69b5eb59ad6628571394"
RUN, ATTEMPT, JOB = 48485723771, 1, 148943983529
ARTIFACT_ID, ARTIFACT_BYTES = 16376632169, 57117
ARTIFACT_SHA256 = "84bf28c357d14ae5d095d537631cae44aea20af71e6f929e04f871a4dd24d21e"
PRODUCER_BRANCH = "astra/cylindrical-continuation-energy-20261210-f3f9"
PRODUCER_WORKFLOW = ".github/workflows/cylindrical-continuation-energy-f3f9.yml"
PRODUCER_WORKFLOW_SHA256 = "22b613532a9a300d9261959754cf0b2a416131417c15daca60376e3cc4aea434"
RECEIVER_BRANCH = "astra/energy-failure-receive-f3f9"
RECEIVER_WORKFLOW = ".github/workflows/cylindrical-continuation-energy-failure-receiver-f3f9.yml"
SOURCE = "docs/validation/cylindrical-continuation-energy-f3f9/receive_failed_evidence.py"
ARTIFACT_NAME = f"cylindrical-continuation-energy-f3f9-{RUN}-{ATTEMPT}"
MAX_PROVIDER, MAX_ZIP = 4 * 1024**2, 128 * 1024
MAX_MEMBERS, MAX_FILE, MAX_UNPACKED = 128, 8 * 1024**2, 16 * 1024**2
MAX_CAPSULE, FRAME_BYTES = 32 * 1024**2, 4096
PREFIX = "CYLINDRICAL_ENERGY_FAILURE_"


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


def parse(raw):
    def pairs(rows):
        result = {}
        for key, value in rows:
            need(key not in result, "JSON_DUPLICATE_KEY")
            result[key] = value
        return result
    def reject(value):
        raise ValueError("JSON_NONFINITE")
    return json.loads(raw.decode("utf-8", errors="strict"),
                      object_pairs_hook=pairs, parse_constant=reject)


def packet_files(path):
    """Read bounded canonical regular members; never extract archive paths."""
    count = zip_directory_bound(path)
    result, names, total = {}, set(), 0
    with zipfile.ZipFile(path) as archive:
        entries = archive.infolist()
        need(len(entries) == count, "ZIP_MEMBER_COUNT")
        for entry in entries:
            name = entry.filename[:-1] if entry.is_dir() else entry.filename
            need(entry.orig_filename == entry.filename, "ZIP_NUL_PATH")
            need(re.fullmatch(r"[A-Za-z0-9_./-]+", name) is not None
                 and not name.startswith("/") and
                 all(part not in ("", ".", "..") for part in name.split("/"))
                 and name.lower() not in names, "ZIP_CANONICAL_PATH")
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
            if entry.is_dir():
                need(entry.file_size == 0, "ZIP_DIRECTORY_SIZE")
                continue
            with archive.open(entry) as stream:
                raw = stream.read(MAX_FILE + 1)
            need(len(raw) == entry.file_size <= MAX_FILE, "ZIP_DECODED_SIZE")
            need(raw.decode("utf-8", errors="strict").encode("utf-8") == raw,
                 "LOSSLESS_ARTIFACT_UTF8")
            result[entry.filename] = raw
    inventory = parse(result["inventory.json"])
    need(type(inventory) is dict and set(inventory) | {"inventory.json"} == set(result)
         and "inventory.json" not in inventory, "ORIGINAL_COMPLETE_INVENTORY")
    for name, row in inventory.items():
        need(type(row) is dict and set(row) == {"bytes", "sha256"}
             and type(row["bytes"]) is int and row["bytes"] == len(result[name])
             and row["sha256"] == sha(result[name]), "ORIGINAL_MEMBER_HASH")
    need(bool(result["run/logs/incremental.log"]), "MISSING_ORIGINAL_DIAGNOSTICS")
    context = parse(result["context.json"])
    need(context["schema"] == "cylindrical-continuation-energy-evidence-f3f9/v1"
         and context["source_commit"] == context["workflow_sha"] == PROOF
         and context["run_id"] == str(RUN) and context["run_attempt"] == str(ATTEMPT)
         and context["workflow_ref"] ==
             REPO + "/" + PRODUCER_WORKFLOW + "@refs/heads/" + PRODUCER_BRANCH
         and context["build_outcome"] == "failure", "FAILED_PACKET_CONTEXT")
    return result


def emit(payload, binding):
    need(len(payload) <= MAX_CAPSULE and payload.isascii(), "CAPSULE_BOUND")
    frames = (len(payload) + FRAME_BYTES - 1) // FRAME_BYTES
    header = {"schema": "cylindrical-energy-failure-frames-f3f9/v1",
              "encoding": "canonical-ascii-json", "payload_bytes": len(payload),
              "payload_sha256": sha(payload), "frames": frames, "frame_bytes": FRAME_BYTES,
              "producer_run": RUN, "producer_attempt": ATTEMPT, "status": "failure",
              "mathematical_acceptance": False, **binding}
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
    commit = git(repo, "rev-parse", "HEAD").decode().strip()
    need(re.fullmatch("[0-9a-f]{40}", commit) and
         commit == os.environ.get("GITHUB_SHA") == os.environ.get("GITHUB_WORKFLOW_SHA")
         and os.environ.get("GITHUB_REPOSITORY") == REPO
         and os.environ.get("GITHUB_REF") == "refs/heads/" + RECEIVER_BRANCH
         and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_WORKFLOW_REF") ==
             REPO + "/" + RECEIVER_WORKFLOW + "@refs/heads/" + RECEIVER_BRANCH,
         "RECEIVER_CONTEXT")
    need(git(repo, "merge-base", BASE, commit).decode().strip() == BASE, "RECEIVER_BASE")
    own = read(repo / SOURCE, 128 * 1024)
    need(sha(own) == os.environ.get("RECEIVER_SOURCE_SHA256")
         and own == git(repo, "show", commit + ":" + SOURCE), "RECEIVER_SOURCE_PIN")
    producer = read(repo / PRODUCER_WORKFLOW, 128 * 1024)
    need(sha(producer) == PRODUCER_WORKFLOW_SHA256
         and producer == git(repo, "show", PROOF + ":" + PRODUCER_WORKFLOW),
         "PRODUCER_WORKFLOW_PIN")
    work = repo / ".energy-failure-receiver-f3f9"
    need(not work.exists() and not work.is_symlink(), "NEW_RECEIVER_DIRECTORY")
    work.mkdir()
    token = os.environ["GH_TOKEN"]
    run = api(f"/repos/{REPO}/actions/runs/{RUN}/attempts/{ATTEMPT}",
              work / "provider/run.json", token, parse)
    job = api(f"/repos/{REPO}/actions/jobs/{JOB}", work / "provider/job.json", token, parse)
    need(run["id"] == RUN and run["run_attempt"] == ATTEMPT and run["head_sha"] == PROOF
         and run["path"] == PRODUCER_WORKFLOW and run["head_branch"] == PRODUCER_BRANCH
         and run["event"] == "push" and run["status"] == "completed" and run["conclusion"] == "failure"
         and run["repository"]["full_name"] == run["head_repository"]["full_name"] == REPO
         and run["repository"]["id"] == run["head_repository"]["id"] == 1477884363,
         "FAILED_EXACT_PRODUCER")
    need(job["id"] == JOB and job["run_id"] == RUN and job["run_attempt"] == ATTEMPT
         and job["head_sha"] == PROOF and job["name"] == "check"
         and job["status"] == "completed" and job["conclusion"] == "failure", "FAILED_EXACT_JOB")
    required = {
        "Verify the exact source and unchanged common controllers": "success",
        "Run the unchanged incremental and fresh owned-root checker": "failure",
        "Preserve source-bound logs, receipts, and fresh owned outputs": "success",
        "Publish the original scoped evidence": "success",
    }
    for name, conclusion in required.items():
        steps = [step for step in job["steps"] if step["name"] == name]
        need(len(steps) == 1 and steps[0]["status"] == "completed"
             and steps[0]["conclusion"] == conclusion, "REQUIRED_PRODUCER_STEP")
    listing = api(f"/repos/{REPO}/actions/runs/{RUN}/artifacts?per_page=100",
                  work / "provider/artifacts.json", token, parse)
    need(type(listing["artifacts"]) is list and len(listing["artifacts"]) ==
         listing["total_count"] <= 100, "COMPLETE_PROVIDER_ARTIFACT_LIST")
    matches = [a for a in listing["artifacts"] if a["name"] == ARTIFACT_NAME]
    need(len(matches) == 1 and matches[0]["id"] == ARTIFACT_ID, "UNIQUE_EXACT_ARTIFACT")
    selected = matches[0]
    artifact = api(f"/repos/{REPO}/actions/artifacts/{ARTIFACT_ID}",
                   work / "provider/artifact.json", token, parse)
    for key in ("id", "name", "size_in_bytes", "digest", "expired", "workflow_run"):
        need(artifact[key] == selected[key], "ARTIFACT_PROVIDER_BINDING")
    origin = artifact["workflow_run"]
    need(artifact["id"] == ARTIFACT_ID and artifact["name"] == ARTIFACT_NAME
         and artifact["expired"] is False and artifact["size_in_bytes"] == ARTIFACT_BYTES
         and artifact["digest"] == "sha256:" + ARTIFACT_SHA256
         and origin["id"] == RUN and origin["head_sha"] == PROOF
         and origin["head_branch"] == PRODUCER_BRANCH
         and origin["repository_id"] == origin["head_repository_id"] == 1477884363,
         "ARTIFACT_ORIGIN_AND_PIN")
    instant = lambda s: dt.datetime.fromisoformat(s.replace("Z", "+00:00"))
    need(instant(job["started_at"]) <= instant(artifact["created_at"]) <=
         instant(job["completed_at"]) and instant(artifact["expires_at"]) > dt.datetime.now(dt.timezone.utc),
         "ARTIFACT_ATTEMPT_TIME")
    original = work / "original.zip"
    downloaded = download(artifact, token, original)
    zip_raw = read(original, MAX_ZIP)
    need(downloaded == {"bytes": len(zip_raw), "sha256": sha(zip_raw)}, "ORIGINAL_ZIP_CHANGED")
    members = packet_files(original)
    text_files = {}
    for name, raw in sorted(members.items()):
        text_files["original/" + name] = {**identity(raw), "content": raw.decode("utf-8")}
    for path in sorted((work / "provider").iterdir()):
        raw = read(path, MAX_PROVIDER)
        text_files["provider/" + path.name] = {**identity(raw), "content": raw.decode("utf-8")}
    binding = {"receiver_commit": commit, "receiver_sha256": sha(own)}
    capsule = {
        "schema": "cylindrical-energy-failed-packet-f3f9/v1", "status": "failure",
        "stage": "failed-build-archival-transport", "mathematical_acceptance": False,
        "lean_compilation_performed": False, "success_verifier_invoked": False,
        "audit_extractor_invoked": False, "source_commit": PROOF,
        "producer_run": RUN, "producer_attempt": ATTEMPT, "producer_job": JOB,
        "artifact_id": ARTIFACT_ID, "artifact_name": ARTIFACT_NAME, "receiver": binding,
        "text_files": text_files,
        "original_zip": {**identity(zip_raw), "encoding": "base64",
                         "base64": base64.b64encode(zip_raw).decode("ascii")},
        "scope": "Original failed packet, complete original diagnostics and authenticated provider metadata only. "
                 "No successful compilation, fresh audit, or mathematical acceptance is asserted. "
                 "Original ZIP and full capsule are retained as Actions artifacts under repository access controls.",
    }
    payload = canonical(capsule)
    need(len(payload) <= MAX_CAPSULE and read(repo / SOURCE, 128 * 1024) == own
         and read(original, MAX_ZIP) == zip_raw, "FINAL_BOUND_OR_CHANGED_INPUT")
    write(work / "capsule.json", payload)
    emit(payload, binding)


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        code = str(error)
        if re.fullmatch("[A-Z0-9_]{1,80}", code) is None:
            code = "INPUT_OR_RUNTIME_ERROR"
        print(PREFIX + "REFUSED " + json.dumps({"status": "failure",
              "mathematical_acceptance": False, "check": code}))
        sys.exit(1)
