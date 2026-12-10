#!/usr/bin/env python3
"""Reconstruct exactly one reviewed V14 evidence archive; create no ref or commit."""
import argparse
import base64
import hashlib
import io
import json
import lzma
import os
import re
import stat
import tarfile
import urllib.error
import urllib.parse
import urllib.request
import zipfile
from concurrent.futures import ThreadPoolExecutor
from pathlib import Path, PurePosixPath

REPO = "gexahedron/unit-vector-flows-lean"
EXECUTION_REF = "refs/heads/codex/identity-bundle-export-20261210-aa86"
SOURCE = "2a2f3e7872c69b925ab55e7051879c1602fb64f5"
PRODUCER = "7b01294632671a39873a09c6ac104b09c17b907c"
RUN = 48525338043
JOB = 149078480457
ARCHIVE = {"bytes": 9853816, "sha256": "e77e8b7e65ee3c23cd5f84ea1fca79de392885573ee54cca5fd8cc86dc360ca4", "gitBlob": "9082a73680bc7bf6de3bacc709b11e97b2bf911b"}
CONTENTS = {"gitBlob": "1fea9fafe913fa7b2ec4edb10d41f986187748f6", "sha256": "6c886684594179f82368cccb874dd784f614569aba57a48635dcd6a7b46079f0", "bytes": 128651}
DIAGNOSTIC = {"artifactId": 16397803649, "run": RUN, "bytes": 19134955, "sha256": "59e5e6c4b6f220a2ff718c59e97905f798b4a5a217144ac2bf75941f1b360245"}

def require(ok, label):
    if not ok:
        raise RuntimeError(label)

def sha256(body):
    return hashlib.sha256(body).hexdigest()

def git_blob(body):
    h = hashlib.sha1()
    h.update(b"blob " + str(len(body)).encode() + b"\0")
    h.update(body)
    return h.hexdigest()

def safe_path(name):
    p = PurePosixPath(name)
    return bool(name) and not p.is_absolute() and ".." not in p.parts and "\\" not in name and "\0" not in name and str(p) == name

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def reconstruct(zip_path, payloads, contents_bytes, destination):
    contents = json.loads(contents_bytes)
    require(contents["schema"] == "identity-v14-complete-compiled-evidence/v1", "Contents schema mismatch")
    require(contents["source_commit"] == SOURCE and contents["helper_commit"] == PRODUCER, "Contents producer mismatch")
    require(contents["producer_run"] == RUN and contents["producer_attempt"] == 1 and contents["producer_job"] == JOB, "Contents run mismatch")
    require(contents["payload_files"] == 341 and contents["payload_bytes"] == 61201265, "Contents count mismatch")
    rows = contents["files"]
    require(len(rows) == 341 and len({r["path"] for r in rows}) == 341, "Duplicate contents member")
    by_path = {r["path"]: r for r in rows}
    require(all(safe_path(p) for p in by_path), "Unsafe contents path")
    extra = {p for p in by_path if not p.startswith("diagnostic/")}
    require(len(extra) == 31 and set(payloads) == extra, "Additional payload coverage mismatch")
    for name, body in payloads.items():
        row = by_path[name]
        require(len(body) == row["bytes"] and sha256(body) == row["sha256"], "Additional payload identity mismatch")
    original_rows = json.loads(payloads["qualified-member-manifest.json"])
    original = {r["name"]: r for r in original_rows}
    require(len(original_rows) == len(original) == 311, "Original ZIP member count mismatch")
    wanted = {p.removeprefix("diagnostic/") for p in by_path if p.startswith("diagnostic/")}
    require(len(wanted) == 310 and wanted | {"donor-checkpoint.json"} == set(original), "Original ZIP coverage mismatch")
    require(zip_path.stat().st_size == DIAGNOSTIC["bytes"] and sha256(zip_path.read_bytes()) == DIAGNOSTIC["sha256"], "Original ZIP identity mismatch")
    with zipfile.ZipFile(zip_path) as z:
        infos = z.infolist()
        require(len(infos) == 311 and sum(i.file_size for i in infos) == 75655586, "ZIP expansion bound mismatch")
        require(len({i.filename for i in infos}) == 311 and {i.filename for i in infos} == set(original), "ZIP membership mismatch")
        for info in infos:
            require(safe_path(info.filename) and not info.is_dir(), "Unsafe ZIP path")
            kind = stat.S_IFMT(info.external_attr >> 16)
            require(kind in (0, stat.S_IFREG) and not (info.flag_bits & 1), "Unsafe ZIP type or encryption")
            require(info.compress_type in (zipfile.ZIP_STORED, zipfile.ZIP_DEFLATED), "Unexpected ZIP compression")
            require(0 <= info.file_size <= 48 * 1024 * 1024, "ZIP member too large")
            body = z.read(info)
            row = original[info.filename]
            require(len(body) == row["bytes"] and sha256(body) == row["sha256"] and format(info.CRC, "08x") == row["crc32"], "Original ZIP member identity mismatch")
            require(info.compress_size == row["compressed_bytes"], "ZIP compressed-size mismatch")

        def add(tar, name, body):
            info = tarfile.TarInfo(name)
            info.size = len(body)
            info.mode = 0o644
            info.uid = info.gid = 0
            info.uname = info.gname = ""
            info.mtime = 0
            tar.addfile(info, io.BytesIO(body))

        with lzma.open(destination, "wb", preset=6) as compressed:
            with tarfile.open(fileobj=compressed, mode="w|", format=tarfile.PAX_FORMAT) as tar:
                for name in sorted(by_path):
                    body = z.read(name.removeprefix("diagnostic/")) if name.startswith("diagnostic/") else payloads[name]
                    row = by_path[name]
                    require(len(body) == row["bytes"] and sha256(body) == row["sha256"], "Archive payload mismatch")
                    add(tar, name, body)
                add(tar, "contents-manifest.json", contents_bytes)
    archive = destination.read_bytes()
    require(len(archive) == ARCHIVE["bytes"] and sha256(archive) == ARCHIVE["sha256"] and git_blob(archive) == ARCHIVE["gitBlob"], "Reconstructed archive is not byte-identical")
    return archive

def main():
    parser = argparse.ArgumentParser()
    parser.add_argument("--control", required=True)
    parser.add_argument("--output", required=True)
    args = parser.parse_args()
    require(os.environ.get("GITHUB_REPOSITORY") == REPO, "Wrong execution repository")
    require(os.environ.get("GITHUB_REF") == EXECUTION_REF and os.environ.get("GITHUB_EVENT_NAME") == "push", "Wrong execution branch or event")
    require(re.fullmatch(r"[0-9a-f]{40}", os.environ.get("GITHUB_SHA", "")) is not None, "Missing receiver commit")
    require(sha256(Path(__file__).read_bytes()) == os.environ["EXPECTED_SCRIPT_SHA256"], "Receiver script pin mismatch")
    control_bytes = Path(args.control).read_bytes()
    require(sha256(control_bytes) == os.environ["EXPECTED_CONTROL_SHA256"], "Receiver control pin mismatch")
    control = json.loads(control_bytes)
    require(set(control) == {"schema", "archive", "contentsManifest", "diagnostic", "payloads"}, "Unexpected control fields")
    require(control["schema"] == "identity-v14-exact-bundle-reconstruction/v1", "Control schema mismatch")
    require(control["archive"] == ARCHIVE and control["contentsManifest"] == CONTENTS and control["diagnostic"] == DIAGNOSTIC, "Control fixed identity mismatch")
    entries = control["payloads"]
    require(len(entries) == 31 and len({p["path"] for p in entries}) == 31, "Payload control count mismatch")
    for row in entries:
        require(set(row) == {"path", "bytes", "sha256", "gitBlob"} and safe_path(row["path"]) and not row["path"].startswith("diagnostic/"), "Unsafe payload control")
        require(type(row["bytes"]) is int and 0 < row["bytes"] <= 150000, "Payload size bound mismatch")
        require(re.fullmatch(r"[0-9a-f]{40}", row["gitBlob"]) is not None and re.fullmatch(r"[0-9a-f]{64}", row["sha256"]) is not None, "Payload digest syntax mismatch")

    token = os.environ["GH_TOKEN"]
    require(bool(token), "Missing scoped token")
    opener = urllib.request.build_opener(NoRedirect())
    api_headers = {"Authorization": "Bearer " + token, "Accept": "application/vnd.github+json", "X-GitHub-Api-Version": "2022-11-28", "User-Agent": "identity-aa863-exact-bundle-reconstruction"}
    def request(path, limit, payload=None):
        require(path.startswith("/repos/" + REPO + "/"), "API scope escaped")
        if payload is not None:
            require(path == "/repos/" + REPO + "/git/blobs", "POST endpoint is not the fixed immutable-blob endpoint")
        req = urllib.request.Request("https://api.github.com" + path, data=payload, headers={**api_headers, **({"Content-Type": "application/json"} if payload is not None else {})}, method="POST" if payload is not None else "GET")
        with opener.open(req, timeout=60) as response:
            require(response.status in ([201] if payload is not None else [200]), "Unexpected API status")
            body = response.read(limit + 1)
        require(len(body) <= limit, "API response exceeds bound")
        return json.loads(body)

    def fetch_blob(blob, size, digest):
        require(re.fullmatch(r"[0-9a-f]{40}", blob) is not None, "Invalid Git blob")
        row = request("/repos/" + REPO + "/git/blobs/" + blob, size * 2 + 16384)
        require(row.get("sha") == blob and row.get("size") == size and row.get("encoding") == "base64", "Git blob metadata mismatch")
        body = base64.b64decode(row["content"].replace("\n", ""), validate=True)
        require(len(body) == size and sha256(body) == digest and git_blob(body) == blob, "Git blob bytes mismatch")
        return body

    run = request("/repos/" + REPO + "/actions/runs/" + str(RUN), 131072)
    require(run["id"] == RUN and run["head_sha"] == PRODUCER and run["run_attempt"] == 1 and run["status"] == "completed" and run["conclusion"] == "success", "Compiler producer mismatch")
    require(run["repository"]["full_name"] == REPO and run["head_repository"]["full_name"] == REPO, "Compiler repository mismatch")
    job = request("/repos/" + REPO + "/actions/jobs/" + str(JOB), 131072)
    require(job["id"] == JOB and job["run_id"] == RUN and job["run_attempt"] == 1 and job["head_sha"] == PRODUCER and job["status"] == "completed" and job["conclusion"] == "success", "Compiler job mismatch")
    artifact_path = "/repos/" + REPO + "/actions/artifacts/" + str(DIAGNOSTIC["artifactId"])
    artifact = request(artifact_path, 131072)
    require(artifact["id"] == DIAGNOSTIC["artifactId"] and artifact["size_in_bytes"] == DIAGNOSTIC["bytes"] and artifact["digest"] == "sha256:" + DIAGNOSTIC["sha256"] and artifact["expired"] is False, "Artifact metadata mismatch")
    producer = artifact["workflow_run"]
    require(producer["id"] == RUN and producer["head_sha"] == PRODUCER and producer["repository_id"] == producer["head_repository_id"] == 1477884363, "Artifact producer mismatch")
    req = urllib.request.Request("https://api.github.com" + artifact_path + "/zip", headers=api_headers)
    try:
        opener.open(req, timeout=60)
        raise RuntimeError("Expected authenticated artifact redirect")
    except urllib.error.HTTPError as error:
        require(error.code in (301, 302, 303, 307, 308), "Artifact redirect failed")
        location = error.headers.get("Location", "")
    parsed = urllib.parse.urlsplit(location)
    require(parsed.scheme == "https" and bool(parsed.hostname) and not parsed.username and not parsed.password and not parsed.fragment, "Unsafe artifact redirect")
    out = Path(args.output)
    out.mkdir(parents=True, exist_ok=True)
    zip_path = out / "diagnostic.zip"
    # The signed download receives no Authorization header or other credential.
    download = urllib.request.Request(location, headers={"User-Agent": "identity-aa863-exact-bundle-reconstruction"})
    with opener.open(download, timeout=60) as response, zip_path.open("wb") as target:
        total = 0
        while True:
            chunk = response.read(1024 * 1024)
            if not chunk:
                break
            total += len(chunk)
            require(total <= DIAGNOSTIC["bytes"], "Artifact download exceeds exact bound")
            target.write(chunk)
    require(total == DIAGNOSTIC["bytes"] and sha256(zip_path.read_bytes()) == DIAGNOSTIC["sha256"], "Complete original artifact hash mismatch")
    contents_bytes = fetch_blob(CONTENTS["gitBlob"], CONTENTS["bytes"], CONTENTS["sha256"])
    def get_payload(row):
        body = fetch_blob(row["gitBlob"], row["bytes"], row["sha256"])
        require(body.decode("utf-8").encode("utf-8") == body, "Payload must be exact UTF-8")
        return row["path"], body
    with ThreadPoolExecutor(max_workers=8) as pool:
        payloads = dict(pool.map(get_payload, entries))
    archive_path = out / "v14-complete-compiled-evidence.tar.xz"
    archive = reconstruct(zip_path, payloads, contents_bytes, archive_path)
    print(json.dumps({"status": "exact-archive-reconstructed", "bytes": len(archive), "sha256": sha256(archive), "git_blob": git_blob(archive)}), flush=True)
    payload = json.dumps({"content": base64.b64encode(archive).decode("ascii"), "encoding": "base64"}).encode()
    created = request("/repos/" + REPO + "/git/blobs", 16384, payload)
    require(created.get("sha") == ARCHIVE["gitBlob"], "Created archive Git blob mismatch")
    readback = fetch_blob(ARCHIVE["gitBlob"], ARCHIVE["bytes"], ARCHIVE["sha256"])
    require(readback == archive, "Complete final blob readback mismatch")
    receipt = {"schema": "identity-v14-exact-bundle-reconstruction-receipt/v1", "status": "exact-original-archive-created-and-fully-read-back", "receiver_commit": os.environ["GITHUB_SHA"], "receiver_run": os.environ["GITHUB_RUN_ID"], "receiver_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "control_sha256": sha256(control_bytes), "script_sha256": sha256(Path(__file__).read_bytes()), "compiler_source": SOURCE, "compiler_helper": PRODUCER, "compiler_run": RUN, "compiler_job": JOB, "diagnostic": DIAGNOSTIC, "contents_manifest": CONTENTS, "archive": ARCHIVE, "payloads": entries, "diagnostic_members": 311, "retained_diagnostic_members": 310, "additional_payloads": 31, "archive_members": 342, "full_original_zip_checked": True, "all_member_crc_sha_checked": True, "whole_readback_verified": True, "lean_rerun": False, "ref_or_commit_written": False, "acceptance_changed": False}
    receipt_bytes = (json.dumps(receipt, indent=2) + "\n").encode("utf-8")
    (out / "receipt.json").write_bytes(receipt_bytes)
    receipt_blob = git_blob(receipt_bytes)
    receipt_digest = sha256(receipt_bytes)
    receipt_payload = json.dumps({"content": base64.b64encode(receipt_bytes).decode("ascii"), "encoding": "base64"}).encode()
    receipt_created = request("/repos/" + REPO + "/git/blobs", 16384, receipt_payload)
    require(receipt_created.get("sha") == receipt_blob, "Created receipt Git blob mismatch")
    receipt_readback = fetch_blob(receipt_blob, len(receipt_bytes), receipt_digest)
    require(receipt_readback == receipt_bytes, "Complete receipt readback mismatch")
    print("BUNDLE_EXPORT " + json.dumps({"archive": ARCHIVE, "receipt_git_blob": receipt_blob, "receipt_sha256": receipt_digest, "receipt_bytes": len(receipt_bytes), "receiver_commit": os.environ["GITHUB_SHA"], "receiver_run": os.environ["GITHUB_RUN_ID"], "receiver_attempt": os.environ["GITHUB_RUN_ATTEMPT"], "full_archive_and_receipt_readback": True, "ref_or_commit_written": False, "acceptance_changed": False}), flush=True)

if __name__ == "__main__":
    main()
