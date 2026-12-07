"""Publish seven already-reviewed immutable Git blobs; never update a ref."""
import base64
import gzip
import hashlib
import json
import os
from pathlib import Path
import subprocess
import sys
import urllib.request

BASE = "994e8171457356fa54d25cf065abdb6b61271499"
GZIP_SHA = "534d520ade701714b17a58149569964e79f46b290353648abb03d27917c4d22c"
PAYLOAD_SHA = "d962e7fd4a56adbfbc56d1ae8506df3d6eed92ae5f5a675554ae900292d80b2f"
EXPECTED = {
    "blueprint/milestones.json": "80ce677ae74442a0ffa4ba291395fa0f1a217827",
    "blueprint/atomic/catalogue.json": "bf0ee6b6beda3f8b2a297dd1cfcaf51285db72c1",
    "blueprint/evidence/complete-source-audit.json": "d4c33def13b1490d0a5df6449ac6886a51f297e6",
    "blueprint/index.html": "8bff3e51e7e4cc6c66429c3289678c5b68ad554d",
    "blueprint/evidence/continuation-boundary-collar/consumed-receipt-manifest.json": "b260d5e3c41436c891b02cfbb59976c64059ab41",
    "blueprint/evidence/continuation-boundary-collar/recovered-review-inputs.json": "e407180b5e777c1edc0d2be6b69204d3861af4d1",
    "blueprint/evidence/continuation-boundary-collar/strict-root-receipts.json": "5d678798f8bddb7f4cf1161256844f3971752bf7",
}


def sha256(data):
    return hashlib.sha256(data).hexdigest()


directory = Path(__file__).parent
parts = sorted(directory.glob("payload-*.b64"))
assert [p.name for p in parts] == [f"payload-{i:03}.b64" for i in range(19)]
compressed = base64.b64decode("".join(p.read_text().strip() for p in parts), validate=True)
assert sha256(compressed) == GZIP_SHA
payload = gzip.decompress(compressed)
assert len(payload) < 10_000_000 and sha256(payload) == PAYLOAD_SHA
packet = json.loads(payload)
assert packet["schema"] == "exact-collar-blob-publication/v1"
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
            data = data[:start] + base64.b64decode(replacement, validate=True) + data[end:]
            upper = start
    else:
        data = base64.b64decode(item["full_base64"], validate=True)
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

