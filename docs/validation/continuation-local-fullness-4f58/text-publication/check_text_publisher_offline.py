#!/usr/bin/env python3
"""Local author checks; all HTTP operations are mocked and no token is read."""
import contextlib
import email.message
import hashlib
import importlib.util
import io
import json
import pathlib
import tempfile
import urllib.error
from unittest import mock

ROOT = pathlib.Path(__file__).resolve().parent
SOURCE = ROOT / "publish_continuation_text_evidence_4f58.py"
ARCHIVE = ROOT.parent / "recovered-evidence/original-artifact.zip"
spec = importlib.util.spec_from_file_location("reviewed_text_publisher", SOURCE)
publisher = importlib.util.module_from_spec(spec)
spec.loader.exec_module(publisher)
inventories = publisher.checked_inventories(ARCHIVE)
assert len(inventories) == 3
checks = ["Exact original ZIP, inner tar and all three selected JSON members passed byte/hash/UTF8 checks"]


class Reply:
    status = 201

    def __init__(self, data, status=201):
        self.stream = io.BytesIO(data)
        self.status = status

    def read(self, amount=-1):
        return self.stream.read(amount)

    def __enter__(self):
        return self

    def __exit__(self, *unused):
        self.stream.close()


requests_seen = []


class BlobMock:
    def open(self, request, timeout):
        assert request.full_url == "https://api.github.com/repos/gexahedron/unit-vector-flows-lean/git/blobs"
        assert request.get_method() == "POST" and timeout == 90
        assert request.get_header("Authorization") == "Bearer offline-test-placeholder"
        value = json.loads(request.data)
        assert set(value) == {"content", "encoding"} and value["encoding"] == "utf-8"
        raw = value["content"].encode("utf-8")
        sha = hashlib.sha1(b"blob " + str(len(raw)).encode("ascii") + b"\0" + raw).hexdigest()
        matches = [s for s, _ in inventories if s["git_blob_sha1"] == sha]
        assert len(matches) == 1
        assert hashlib.sha256(raw).hexdigest() == matches[0]["sha256"]
        assert isinstance(json.loads(raw), dict) and not raw.startswith((b"PK", b"\x1f\x8b"))
        requests_seen.append({"name": matches[0]["name"], "bytes": len(raw), "sha256": matches[0]["sha256"]})
        return Reply(json.dumps({"sha": sha}).encode())


with mock.patch.object(publisher.urllib.request, "build_opener", return_value=BlobMock()):
    for item, text in inventories:
        assert publisher.create_text_blob("offline-test-placeholder", item, text) == item["git_blob_sha1"]
assert len(requests_seen) == 3
checks.append("Mocked write requests were exactly three UTF8 JSON blobs to the single fixed endpoint; no binary/archive body")

redirect_requests = []


class RedirectMock:
    def open(self, request, timeout):
        redirect_requests.append(request)
        assert request.get_method() == "GET" and timeout == 60
        if len(redirect_requests) == 1:
            assert request.full_url.endswith("/actions/artifacts/16359461645/zip")
            assert request.get_header("Authorization") == "Bearer offline-test-placeholder"
            headers = email.message.Message()
            headers["Location"] = "https://artifact.example.invalid/exact.zip?opaque=placeholder"
            raise urllib.error.HTTPError(request.full_url, 302, "Mock redirect", headers, io.BytesIO())
        assert len(redirect_requests) == 2
        assert request.get_header("Authorization") is None
        assert request.full_url == "https://artifact.example.invalid/exact.zip?opaque=placeholder"
        return Reply(ARCHIVE.read_bytes(), status=200)


with tempfile.TemporaryDirectory(prefix="text-publisher-offline-check-") as directory:
    destination = pathlib.Path(directory) / "copy.zip"
    with mock.patch.object(publisher.urllib.request, "build_opener", return_value=RedirectMock()):
        publisher.download_artifact("offline-test-placeholder", destination)
    assert publisher.file_sha256(destination) == publisher.ZIP_SHA256
    assert destination.stat().st_size == publisher.ZIP_BYTES
    checks.append("Mocked artifact redirect strips Authorization, follows HTTPS without credentials, and preserves exact bounded ZIP bytes")
    destination.write_bytes(destination.read_bytes() + b"x")
    try:
        publisher.checked_inventories(destination)
    except publisher.PublisherError as error:
        assert str(error) == "Original artifact identity mismatch"
    else:
        raise AssertionError("A changed original ZIP was accepted")
    checks.append("Changed original ZIP rejected before selected-member inspection")

for location in ("http://artifact.example.invalid/file", "https://name:password@example.invalid/file",
                 "https://artifact.example.invalid:8080/file", "https://artifact.example.invalid/file#fragment"):
    try:
        publisher.check_https_location(location)
    except publisher.PublisherError:
        pass
    else:
        raise AssertionError("Unsafe redirect accepted")
checks.append("HTTP, embedded credentials, nondefault ports and URL fragments rejected in redirect validation")

workflow = ROOT / "continuation-local-fullness-text-publisher-4f58.yml"
import yaml
document = yaml.load(workflow.read_text(), Loader=yaml.BaseLoader)
assert set(document["on"]) == {"push"}
assert document["on"]["push"]["branches"] == [publisher.BRANCH_REF.removeprefix("refs/heads/")]
assert document["permissions"] == {"contents": "write", "actions": "read"}
steps = document["jobs"]["publish-reviewed-text"]["steps"]
assert len(steps) == 3
assert "env" not in steps[0] and set(steps[1]["env"]) == {"GITHUB_TOKEN"}
assert steps[2]["with"]["path"] == "${{ runner.temp }}/continuation-text-4f58/transport-receipt.json"
assert steps[2]["if"] == "always()"
for step in steps[:2]:
    inline = step["run"].split("python3 - <<'PYCODE'\n", 1)[1].split("\nPYCODE", 1)[0]
    compile(inline, "workflow-inline-python", "exec")
source_sha = hashlib.sha256(SOURCE.read_bytes()).hexdigest()
assert workflow.read_text().count(source_sha) == 2
checks.append("Workflow YAML and both inline Python blocks parse; exact source pin occurs twice; only the small receipt is uploaded")

report = {
    "schema": "continuation-three-text-publisher-author-offline-validation/v1",
    "result": "passed",
    "sourceSha256": source_sha,
    "workflowSha256": hashlib.sha256(workflow.read_bytes()).hexdigest(),
    "scope": "Author-run local byte selection and mocked transport checks only; no real network write, token read, CI execution, or mathematical acceptance",
    "realNetworkRequests": 0,
    "realAuthenticationTokensRead": 0,
    "mockedBlobRequests": requests_seen,
    "checks": checks,
}
(ROOT / "author-offline-validation.json").write_text(json.dumps(report, indent=2) + "\n")
print(json.dumps({"result": report["result"], "checks": len(checks), "realNetworkRequests": 0,
                  "sourceSha256": source_sha, "workflowSha256": report["workflowSha256"]}))
