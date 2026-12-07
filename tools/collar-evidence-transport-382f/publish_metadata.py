"""Publish four already-reviewed immutable Git blobs; never update a ref."""
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import urllib.request

BASE = 'b9b96bdc63f64dcdb6f74a7b007403a07d609c1c'
PAYLOAD_SHA = '03eb2d0a33e8184bb97242c90edc70c782862eccabfcb17c6c77ab621d494f8a'
EXPECTED = {'blueprint/milestones.json': '9082ab1f904b37f7297848966448c49873414b65', 'blueprint/atomic/catalogue.json': 'a11c8f9e566025c8beb363d08c114dfbc853419e', 'blueprint/evidence/complete-source-audit.json': 'fb7c97aea1f160dab9b67b47e94475aa063da022', 'blueprint/index.html': 'ef7512e0f685181e8beb8287bac5822f741dda6e'}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


directory = Path(__file__).parent
payload = (directory / "metadata-packet.json").read_bytes()
assert len(payload) < 100_000 and sha256(payload) == PAYLOAD_SHA
packet = json.loads(payload)
assert packet["schema"] == "exact-collar-metadata-publication/v1"
assert packet["base_commit"] == BASE
assert len(packet["files"]) == len(EXPECTED)
assert {f["path"] for f in packet["files"]} == set(EXPECTED)
verified = []
for item in packet["files"]:
    path = item["path"]
    if "edits" in item:
        data = subprocess.check_output(["git", "show", BASE + ":" + path])
        assert sha256(data) == item["base_sha256"]
        upper = len(data)
        for start, end, replacement in item["edits"]:
            assert 0 <= start <= end <= upper
            data = data[:start] + replacement.encode("utf-8") + data[end:]
            upper = start
    else:
        raise AssertionError("Only inspected text edits are permitted")
    assert len(data) == item["bytes"] and sha256(data) == item["sha256"]
    blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
    assert blob == item["git_blob"] == EXPECTED[path]
    verified.append((path, blob, data))

dry_run = sys.argv[1:] == ["--verify-only"]
assert dry_run or not sys.argv[1:]
for path, blob, data in verified:
    if not dry_run:
        body = json.dumps({"content": base64.b64encode(data).decode(), "encoding": "base64"}).encode()
        request = urllib.request.Request(
            "https://api.github.com/repos/gexahedron/unit-vector-flows-lean/git/blobs",
            data=body,
            headers={
                "Authorization": "Bearer " + os.environ["GITHUB_TOKEN"],
                "Accept": "application/vnd.github+json",
                "Content-Type": "application/json",
                "X-GitHub-Api-Version": "2022-11-28",
            },
            method="POST",
        )
        with urllib.request.urlopen(request, timeout=60) as response:
            result = json.load(response)
        assert result["sha"] == blob
    print(json.dumps({"path": path, "git_blob": blob, "bytes": len(data), "published": not dry_run}), flush=True)

