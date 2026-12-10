#!/usr/bin/env python3
"""Pure transport fixtures; no live API, artifact download, Lean or acceptance."""
import argparse
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import tempfile
from unittest.mock import patch
import urllib.error
import zipfile


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--helper", type=Path, required=True)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    source = args.helper.read_bytes()
    pin = hashlib.sha256(source).hexdigest()
    spec = importlib.util.spec_from_file_location("ea06_recovery_fixture", args.helper)
    helper = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(helper)
    checks = []

    def rejected(action):
        try:
            action()
        except ValueError:
            return
        raise AssertionError("Expected fail-closed rejection")

    with patch.dict(os.environ, {"GITHUB_TOKEN": "synthetic-fixture-token",
                                "GH_TOKEN": "synthetic-fixture-token",
                                "GIT_CONFIG_COUNT": "1", "GIT_CONFIG_VALUE_0": "secret"}):
        env = helper.clean_environment()
        assert "GITHUB_TOKEN" not in env and "GH_TOKEN" not in env
        assert not any(k.startswith("GIT_CONFIG_") for k in env)
        assert env["GIT_NO_LAZY_FETCH"] == env["GIT_NO_REPLACE_OBJECTS"] == "1"
    checks.append("child environment removes token and injected Git configuration")

    signed = "https://fixture.blob.core.windows.net/container/object?fixture=1"
    observed = []

    class FakeOpener:
        def open(self, request, timeout):
            assert request.full_url == ("https://api.github.com/repos/" + helper.REPOSITORY
                                        + f"/actions/artifacts/{helper.ARTIFACT}/zip")
            assert request.get_method() == "GET" and timeout == 60
            assert request.get_header("Authorization") == "Bearer synthetic-fixture-token"
            observed.append(request.full_url)
            raise urllib.error.HTTPError(request.full_url, 302, "fixture", {"Location": signed}, None)

    with patch.object(helper.urllib.request, "build_opener", return_value=FakeOpener()):
        assert helper.api_get(f"actions/artifacts/{helper.ARTIFACT}/zip", "synthetic-fixture-token", redirect=True) == signed
        rejected(lambda: helper.api_get("git/refs/heads/main", "synthetic-fixture-token"))
    assert len(observed) == 1
    checks.append("authenticated API request is fixed GET and returns separately handled HTTPS redirect")

    class Response(io.BytesIO):
        status = 200

    with tempfile.TemporaryDirectory(prefix="ea06-recovery-fixture-") as temporary:
        root = Path(temporary)
        work, public = root / "download", root / "public"
        work.mkdir()
        public.mkdir()
        body = b"synthetic bounded artifact bytes\n" * 10
        body_sha = hashlib.sha256(body).hexdigest()
        run = {"id": helper.RUN, "run_attempt": helper.ATTEMPT,
               "head_sha": helper.CONTROLLER, "head_branch": helper.BRANCH,
               "status": "completed", "conclusion": "success",
               "repository": {"full_name": helper.REPOSITORY}}
        artifact = {"id": helper.ARTIFACT, "name": helper.ARTIFACT_NAME,
                    "size_in_bytes": len(body), "digest": "sha256:" + body_sha,
                    "expired": False, "expires_at": "2099-01-01T00:00:00Z",
                    "workflow_run": {"id": helper.RUN, "head_sha": helper.CONTROLLER,
                                     "head_branch": helper.BRANCH}}

        def unsigned_download(request, timeout):
            assert request.full_url == signed and timeout == 60
            assert request.get_header("Authorization") is None
            assert all(key.lower() != "authorization" for key, _ in request.header_items())
            return Response(body)

        with patch.object(helper, "OUTER_BYTES", len(body)), patch.object(helper, "OUTER_SHA", body_sha), \
                patch.object(helper, "api_get", side_effect=[json.dumps(run).encode(), json.dumps(artifact).encode(), signed]), \
                patch.object(helper.urllib.request, "urlopen", side_effect=unsigned_download), \
                patch.dict(os.environ, {"GITHUB_TOKEN": "synthetic-fixture-token"}):
            assert helper.authenticate_and_download(work, public) == artifact
        assert (work / "artifact.zip").read_bytes() == body
        checks.append("download uses a new request without Authorization and preserves exact bounded bytes")

        archive_body = b"synthetic gzip member bytes"
        manifest = b"{}" + b" " * (46145 - 2)
        checksum = b"x" * 82
        packet_work = root / "packet-ok"
        packet_work.mkdir()
        with zipfile.ZipFile(packet_work / "artifact.zip", "w") as z:
            for name, raw in [("evidence.tar.gz", archive_body), ("manifest.json", manifest), ("evidence.sha256", checksum)]:
                z.writestr(name, raw)
        with patch.object(helper, "ARCHIVE_BYTES", len(archive_body)), \
                patch.object(helper, "ARCHIVE_SHA", hashlib.sha256(archive_body).hexdigest()), \
                patch.object(helper, "MANIFEST_SHA", hashlib.sha256(manifest).hexdigest()), \
                patch.object(helper, "CHECKSUM_SHA", hashlib.sha256(checksum).hexdigest()):
            packet = helper.extract_packet(packet_work)
        assert (packet / "evidence.tar.gz").read_bytes() == archive_body
        assert (packet / "manifest.json").read_bytes() == manifest
        assert (packet / "evidence.sha256").read_bytes() == checksum
        checks.append("exact three regular ZIP members roundtrip with all byte and SHA checks")

        bad_work = root / "packet-bad"
        bad_work.mkdir()
        with zipfile.ZipFile(bad_work / "artifact.zip", "w") as z:
            z.writestr("../outside", b"rejected")
        rejected(lambda: helper.extract_packet(bad_work))
        assert not (root / "outside").exists()
        checks.append("unexpected or escaping ZIP inventory fails before extraction")

        raw_report = b'{"fixture":"complete lossless report"}\n' * 50
        report = root / "report.json"
        report.write_bytes(raw_report)
        with patch.object(helper, "REPORT_BYTES", len(raw_report)), \
                patch.object(helper, "REPORT_SHA", hashlib.sha256(raw_report).hexdigest()):
            result = helper.compress_report(report, root / "report.json.gz")
        encoded = (root / "report.json.gz").read_bytes()
        assert helper.gzip.decompress(encoded) == raw_report and encoded[4:8] == b"\0" * 4
        assert result["sha256"] == hashlib.sha256(encoded).hexdigest()
        checks.append("gzip is lossless with mtime zero and its actual compressed identity recorded")
        with patch.object(helper, "REPORT_BYTES", len(raw_report)), patch.object(helper, "REPORT_SHA", "0" * 64):
            rejected(lambda: helper.compress_report(report, root / "wrong-hash.gz"))
        checks.append("wrong complete decompressed report hash fails closed")

    rejected(lambda: helper.parse('{"a":1,"a":2}'))
    for name in ("../outside", "/absolute", "a/../b", "a\nother"):
        rejected(lambda name=name: helper.safe_path(name))
    checks.append("duplicate metadata keys and noncanonical source paths fail closed")
    assert len(helper.PUBLIC_FILES) == 12
    assert args.helper.read_bytes() == source and not args.report.exists()
    record = {"schema": "ea06-evidence-recovery-pure-transport-fixtures/v1",
              "helper_sha256": pin, "test_source_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
              "result": "passed", "checks": checks, "check_count": len(checks),
              "live_network_requests": 0, "artifact_downloads": 0, "compiler_invocations": 0,
              "actual_verifier_runs": 0, "remote_git_writes": 0,
              "acceptance": "pure mocked transport tests only; no proof or packet acceptance"}
    args.report.parent.mkdir(parents=True, exist_ok=True)
    data = (json.dumps(record, indent=2) + "\n").encode()
    args.report.write_bytes(data)
    print(json.dumps({"result": "passed", "check_count": len(checks),
                      "report_sha256": hashlib.sha256(data).hexdigest(), "bytes": len(data)}))


if __name__ == "__main__":
    main()
