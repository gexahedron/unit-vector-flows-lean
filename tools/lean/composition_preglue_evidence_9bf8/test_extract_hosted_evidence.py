#!/usr/bin/env python3
"""Small transport tests: no Lean/cache mutation and no external network."""
import contextlib
import hashlib
import http.server
import importlib.util
import io
import json
from pathlib import Path
import sys
import tarfile
import tempfile
import threading
import unittest
from unittest.mock import patch
import zipfile

spec = importlib.util.spec_from_file_location(
    "extractor", Path(__file__).with_name("extract_hosted_evidence.py"))
extractor = importlib.util.module_from_spec(spec)
spec.loader.exec_module(extractor)


class RangeHandler(http.server.BaseHTTPRequestHandler):
    def do_GET(self):
        data = self.server.payload
        value = self.headers.get("Range", "")
        self.server.ranges.append(value)
        start, end = [int(x) for x in value.removeprefix("bytes=").split("-")]
        body = data[start:end + 1]
        self.send_response(206)
        self.send_header("Content-Range", f"bytes {start}-{end}/{len(data)}")
        self.send_header("Content-Length", str(len(body)))
        self.send_header("ETag", '"synthetic"')
        self.end_headers()
        try:
            self.wfile.write(body)
        except (BrokenPipeError, ConnectionResetError):
            pass

    def log_message(self, *_):
        pass


class TransportTests(unittest.TestCase):
    @classmethod
    def setUpClass(cls):
        cls.server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), RangeHandler)
        cls.server.ranges = []
        cls.thread = threading.Thread(target=cls.server.serve_forever, daemon=True)
        cls.thread.start()

    @classmethod
    def tearDownClass(cls):
        cls.server.shutdown()
        cls.server.server_close()
        cls.thread.join()

    def fixture(self, root, bad_member=False, bad_digest=False, attempt=2):
        head, merge = "b" * 40, "c" * 40
        plan = {"source_commit": merge, "roots": sorted(extractor.MODULES),
                "audits": [extractor.PREFIX + "Audit"],
                "source_sha256": {m: hashlib.sha256(m.encode()).hexdigest()
                                  for m in extractor.MODULES}}
        identity = {"compiler": "synthetic-transport-fixture"}
        runbase = "runs/12345/"
        files = {
            "cache/synthetic/discard.olean": b"cache" * (1024 * 1024),
            runbase + "plan.json": json.dumps(plan).encode(),
            runbase + "summary.json": json.dumps(
                {"plan": plan, "identity": identity,
                 "status": "strict-roots-passed-review-required"}).encode(),
            runbase + "strict-results.json": b'{"records":[]}',
            runbase + "strict-inherited.json": b'{"borrowed":{}}',
            runbase + "logs/" + extractor.PREFIX + "Audit.log": b"synthetic audit\n" * 400,
            runbase + "strict/JainFirst/Unconditional/HomotopyCompositionPreglue/Generic.olean":
                b"synthetic-owned-output",
            runbase + "strict/JainFirst/Unconditional/Peer/Unowned.olean": b"must be discarded",
        }
        inventory = {name: hashlib.sha256(value).hexdigest() for name, value in files.items()}
        if bad_member:
            inventory[runbase + "plan.json"] = "0" * 64
        metadata = {
            "source_commit": merge, "identity": identity, "files_sha256": inventory,
            "producer": {"GITHUB_REPOSITORY": extractor.REPO, "GITHUB_RUN_ID": "7",
                         "GITHUB_RUN_ATTEMPT": str(attempt), "GITHUB_SHA": merge,
                         "GITHUB_EVENT_NAME": "pull_request"}}
        buffer = io.BytesIO()
        with tarfile.open(fileobj=buffer, mode="w:gz") as archive:
            for name, data in [("checkpoint.json", json.dumps(metadata).encode()), *files.items()]:
                entry = tarfile.TarInfo(name)
                entry.size = len(data)
                archive.addfile(entry, io.BytesIO(data))
        checkpoint = buffer.getvalue()
        digest = "f" * 64 if bad_digest else hashlib.sha256(checkpoint).hexdigest()
        zipped = io.BytesIO()
        with zipfile.ZipFile(zipped, "w", compression=zipfile.ZIP_STORED) as archive:
            archive.writestr("checkpoint.tar.gz", checkpoint)
            archive.writestr("checkpoint.sha256", digest + "  checkpoint.tar.gz\n")
        payload = zipped.getvalue()
        self.server.payload = payload
        zip_digest = hashlib.sha256(payload).hexdigest()
        run = {"repository": {"full_name": extractor.REPO},
               "head_repository": {"full_name": extractor.REPO},
               "path": ".github/workflows/lean-ci.yml", "event": "pull_request",
               "head_branch": extractor.BRANCH, "head_sha": head, "status": "completed",
               "id": 7, "run_attempt": attempt}
        artifact = {"workflow_run": {"id": 7, "head_sha": head}, "expired": False, "name": f"lean-checkpoint-{attempt}",
                    "digest": "sha256:" + zip_digest, "id": 8, "size_in_bytes": len(payload)}
        commit = {"sha": merge, "parents": [{"sha": "a" * 40}, {"sha": head}]}
        for name, value in (("run", run), ("artifact", artifact), ("commit", commit)):
            (root / (name + ".json")).write_text(json.dumps(value))
        pack = {"archive": "/runner/.lean-ci/checkpoint.tar.gz", "sha256": digest,
                "bytes": len(checkpoint), "files": len(files)}
        (root / "job.log").write_text(
            "2026-12-10T00:00:00Z [command]/usr/bin/git log -1 --format=%H\n"
            + "2026-12-10T00:00:01Z " + merge + "\n"
            + "2026-12-10T00:00:02Z " + json.dumps(pack) + "\n"
            + "2026-12-10T00:00:03Z SHA256 digest of uploaded artifact zip is " + zip_digest + "\n")
        (root / "url").write_text(
            f"https://127.0.0.1:{self.server.server_port}/artifact.zip")
        return ["extractor", "--url-file", str(root / "url"), "--job-log", str(root / "job.log"),
                "--run-json", str(root / "run.json"), "--artifact-json", str(root / "artifact.json"),
                "--commit-json", str(root / "commit.json"), "--expected-head", head,
                "--expected-attempt", str(attempt), "--output", str(root / "selected"), "--include-owned-outputs"]

    def invoke(self, arguments):
        original = extractor.HTTPRangeReader
        def local_range(url):
            return original(url.replace("https://127.0.0.1:", "http://127.0.0.1:"))
        with patch.object(sys, "argv", arguments), patch.object(
                extractor, "HTTPRangeReader", local_range), contextlib.redirect_stdout(io.StringIO()):
            extractor.main()

    def test_selects_receipts_and_owned_outputs_only(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            self.invoke(self.fixture(root))
            output = root / "selected"
            evidence = json.loads((output / "extraction.json").read_text())
            self.assertFalse((output / "INCOMPLETE").exists())
            self.assertFalse((output / "cache").exists())
            self.assertFalse((output / "runs/12345/strict/JainFirst/Unconditional/Peer").exists())
            self.assertTrue((output / ("runs/12345/logs/" + extractor.PREFIX + "Audit.log.gz")).is_file())
            self.assertTrue((output / "runs/12345/strict/JainFirst/Unconditional/HomotopyCompositionPreglue/Generic.olean.gz").is_file())
            self.assertTrue(evidence["complete_checkpoint_digest_authenticated"])
            self.assertFalse(evidence["artifact_zip_digest_recomputed"])
            self.assertLess(evidence["saved_bytes"], 100000)

    def test_rejects_another_attempt_before_download(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            arguments = self.fixture(root, attempt=1)
            arguments[arguments.index("--expected-attempt") + 1] = "2"
            with patch.object(extractor, "HTTPRangeReader") as reader:
                with self.assertRaisesRegex(ValueError, "Unexpected source run attempt"):
                    self.invoke(arguments)
                reader.assert_not_called()
            self.assertFalse((root / "selected").exists())

    def test_rejects_retained_member_inventory_mismatch(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            with self.assertRaisesRegex(ValueError, "Retained member differs"):
                self.invoke(self.fixture(root, bad_member=True))
            self.assertTrue((root / "selected/INCOMPLETE").exists())
            self.assertFalse((root / "selected/extraction.json").exists())

    def test_rejects_complete_checkpoint_digest_mismatch(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory)
            with self.assertRaisesRegex(ValueError, "Complete inner checkpoint hash/size mismatch"):
                self.invoke(self.fixture(root, bad_digest=True))
            self.assertTrue((root / "selected/INCOMPLETE").exists())
            self.assertFalse((root / "selected/extraction.json").exists())


if __name__ == "__main__":
    unittest.main(verbosity=2)
