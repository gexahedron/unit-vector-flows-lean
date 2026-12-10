#!/usr/bin/env python3
"""Bounded local negative probes for the D032 transport; no network or Lean."""
import hashlib
import importlib.util
import io
import json
from pathlib import Path
import tempfile
from types import SimpleNamespace
import zipfile

source = Path(__file__).with_name("native_interior_hosted_receive_d032.py")
spec = importlib.util.spec_from_file_location("d032_transport_probe", source)
m = importlib.util.module_from_spec(spec)
spec.loader.exec_module(m)
checks = []
def reject(name, fn):
    try:
        fn()
    except (ValueError, SystemExit):
        checks.append({"check": name, "passed": True})
    else:
        raise AssertionError("Expected rejection: " + name)

reject("duplicate-json-key", lambda: m.js('{"x":1,"x":2}'))
reject("nonfinite-json-number", lambda: m.js('{"x":NaN}'))

original_git = m.git
m.git = lambda *args: b"0" * 40 + b"\n"
reject("receiver-rejects-non-hosted-context", lambda: m.consumer_guard(Path.cwd()))
m.git = original_git

with tempfile.TemporaryDirectory(prefix="d032-transport-probes-") as directory:
    root = Path(directory)
    linked = root / "linked"
    plain = root / "plain"
    plain.write_bytes(b"abc")
    linked.symlink_to(plain)
    reject("selected-file-symlink", lambda: m.plain_file(linked))
    reject("bounded-command-output", lambda: m.capture(
        root, ["python3", "-c", "print('x' * 40)"], root / "oversize", 8))
    assert (root / "oversize").stat().st_size <= 8

    large, empty = root / "large", root / "empty"
    raw = b"abc123!\n" * (m.MAX_BLOB_BYTES // 8) + b"x" * 257
    large.write_bytes(raw)
    empty.write_bytes(b"")
    selected = {"large.bin": large, "empty.bin": empty}
    files, total, parts = m.publication_plan(selected)
    assert total == len(raw) and parts == 3
    assert [row["bytes"] for row in files["large.bin"]["parts"]] == [m.MAX_BLOB_BYTES, 257]
    assert files["large.bin"]["sha256"] == hashlib.sha256(raw).hexdigest()
    assert files["empty.bin"]["sha256"] == hashlib.sha256(b"").hexdigest()
    checks.append({"check": "bounded-multipart-order-and-empty-file", "passed": True})
    calls = []
    original_check_output = m.subprocess.check_output
    def mock_api(argv, cwd, input):
        import base64
        assert argv[:6] == ["gh", "api", "--method", "POST",
                            "repos/gexahedron/unit-vector-flows-lean/git/blobs", "--input"]
        assert argv[6] == "-"
        body = json.loads(input)
        payload = base64.b64decode(body["content"], validate=True)
        assert len(payload) <= m.MAX_BLOB_BYTES and body["encoding"] == "base64"
        calls.append(m.record(payload))
        return json.dumps({"sha": m.record(payload)["git_blob_sha1"]}).encode()
    m.subprocess.check_output = mock_api
    publication = root / "publication"
    publication.mkdir()
    published = m.publish(root, publication, selected, files)
    assert len(calls) == 3 and set(published) == set(files)
    checks.append({"check": "publication-only-exact-unreferenced-blob-posts", "passed": True})

    mismatched = root / "mismatched"
    mismatched.mkdir()
    m.subprocess.check_output = lambda *args, **kwargs: b'{"sha":"0000000000000000000000000000000000000000"}'
    reject("provider-returned-blob-identity-mismatch", lambda: m.publish(root, mismatched, selected, files))

    calls.clear()
    m.subprocess.check_output = mock_api
    large.write_bytes(raw[:-1] + b"y")
    changed = root / "changed"
    changed.mkdir()
    reject("changed-file-before-first-part-post", lambda: m.publish(root, changed, {"large.bin": large},
                                                                   {"large.bin": files["large.bin"]}))
    assert calls == []
    m.subprocess.check_output = original_check_output

    badzip = root / "bad.zip"
    with zipfile.ZipFile(badzip, "w") as archive:
        archive.writestr("../manifest.json", "{}")
        archive.writestr("evidence.tar.gz", b"")
        archive.writestr("evidence.sha256", b"")
    reject("zip-member-traversal", lambda: m.fetch_checked_integration(root, badzip, {}))
    linkzip = root / "link.zip"
    with zipfile.ZipFile(linkzip, "w") as archive:
        item = zipfile.ZipInfo("manifest.json")
        item.create_system = 3
        item.external_attr = 0o120777 << 16
        archive.writestr(item, "{}")
        archive.writestr("evidence.tar.gz", b"")
        archive.writestr("evidence.sha256", b"")
    reject("zip-nonregular-manifest", lambda: m.fetch_checked_integration(root, linkzip, {}))

    integration = "2" * 40
    manifest = {
        "schema": "native-interior-scoped-check-evidence-d032/v1",
        "source_commit": integration,
        "producer": {
            "GITHUB_REPOSITORY": m.REPOSITORY, "GITHUB_RUN_ID": str(m.PROOF_RUN),
            "GITHUB_RUN_ATTEMPT": str(m.PROOF_ATTEMPT), "GITHUB_EVENT_NAME": "pull_request",
            "GITHUB_SHA": integration, "PR_HEAD_SHA": m.PROOF_HEAD, "PR_NUMBER": "160",
            "PR_HEAD_REF": m.BRANCH, "CHECKED_BASE_SHA": "3" * 40,
        },
    }
    contextzip = root / "context.zip"
    with zipfile.ZipFile(contextzip, "w") as archive:
        archive.writestr("manifest.json", json.dumps(manifest))
        archive.writestr("evidence.tar.gz", b"")
        archive.writestr("evidence.sha256", b"")
    old_run, old_git = m.subprocess.run, m.git
    m.subprocess.run = lambda *args, **kwargs: SimpleNamespace(returncode=0)
    m.git = lambda *args: (integration + " " + "3" * 40 + " " + "4" * 40).encode()
    reject("actual-integration-second-parent-mismatch", lambda: m.fetch_checked_integration(
        root, contextzip, {"head_sha": m.PROOF_HEAD}))
    m.git = lambda *args: (integration + " " + "3" * 40 + " " + m.PROOF_HEAD).encode()
    manifest_bytes, found_source, found_base = m.fetch_checked_integration(
        root, contextzip, {"head_sha": m.PROOF_HEAD})
    assert found_source == integration and found_base == "3" * 40
    checks.append({"check": "actual-pr-integration-distinct-from-provider-head", "passed": True})
    m.subprocess.run, m.git = old_run, old_git

report = {
    "schema": "native-interior-hosted-transport-probes-d032/v1",
    "status": "source-and-local-transport-probes-passed",
    "source_sha256": hashlib.sha256(source.read_bytes()).hexdigest(),
    "checks": checks,
    "network_operations": 0, "lean_invocations": 0,
    "scope": "Transport source probes only; no provider artifact or mathematical acceptance.",
}
destination = Path(__file__).with_name("transport-negative-probes.json")
destination.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
print(json.dumps(report))
