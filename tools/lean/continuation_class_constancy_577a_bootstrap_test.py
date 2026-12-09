#!/usr/bin/env python3
"""Tiny synthetic transport tests; no Lean, network, or real checkpoint download."""
from __future__ import annotations

import contextlib
import copy
import importlib.util
import io
import json
import os
from pathlib import Path
import shutil
import subprocess
import sys
import tarfile
import tempfile
import unittest
from unittest.mock import patch

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location(
    "constancy_bootstrap_under_test", HERE / "continuation_class_constancy_577a_bootstrap.py")
m = importlib.util.module_from_spec(spec)
assert spec.loader is not None
spec.loader.exec_module(m)


class BootstrapTests(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory(prefix="constancy-bootstrap-test-")
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name)
        self.repo, self.state = self.root / "repo", self.root / "state"
        self.repo.mkdir()
        self.state.mkdir()
        self.consumer = "d" * 40
        self.identity = {
            "schema": m.ci.SCHEMA, "platform": "Linux", "architecture": "x86_64",
            "compiler_sha256": m.COMPILER_SHA256, "configuration": m.CONFIGURATION,
            "compiler_version": "SYNTHETIC TEST ONLY", "lake_version": "SYNTHETIC TEST ONLY",
        }
        self.abi = m.ci.abi_key(self.identity)
        self.run = {
            "id": m.RUN_ID, "run_attempt": m.ATTEMPT, "head_sha": m.SOURCE,
            "head_branch": "main", "event": "push", "path": m.WORKFLOW,
            "status": "completed", "conclusion": "success",
            "repository": {"full_name": m.REPOSITORY},
            "head_repository": {"full_name": m.REPOSITORY},
        }
        self.artifact = {
            "id": m.ARTIFACT_ID, "name": m.ARTIFACT_NAME, "expired": False,
            "size_in_bytes": m.ARTIFACT_BYTES, "digest": m.ARTIFACT_DIGEST,
            "workflow_run": {"id": m.RUN_ID, "head_sha": m.SOURCE, "head_branch": "main",
                             "repository_id": 1477884363, "head_repository_id": 1477884363},
        }
        self.listing = {"total_count": 1, "artifacts": [self.artifact]}
        import hashlib
        self.payload = {f"cache/{self.abi}/synthetic.txt": b"SYNTHETIC CACHE FIXTURE ONLY\n",
                        "runs/synthetic/progress.json": b'{"synthetic": true}\n'}
        self.marker = {
            "schema": m.ci.SCHEMA, "identity": self.identity,
            "source_commit": m.SOURCE, "acceptance": "cache-and-progress-only",
            "producer": {"GITHUB_REPOSITORY": m.REPOSITORY, "GITHUB_RUN_ID": str(m.RUN_ID),
                         "GITHUB_RUN_ATTEMPT": "1", "GITHUB_WORKFLOW_SHA": m.SOURCE,
                         "GITHUB_EVENT_NAME": "push", "GITHUB_SHA": m.SOURCE},
            "files_sha256": {name: hashlib.sha256(data).hexdigest()
                             for name, data in self.payload.items()},
        }
        self.archive = self.root / "synthetic.tar.gz"
        with tarfile.open(self.archive, "w:gz") as tar:
            for name, data in {"checkpoint.json": json.dumps(self.marker).encode(),
                               **self.payload}.items():
                info = tarfile.TarInfo(name)
                info.size = len(data)
                tar.addfile(info, io.BytesIO(data))
        # Only this private imported test instance uses tiny fixture pins. There
        # is no production CLI/env override for any pinned producer or checksum.
        small = patch.multiple(m, ABI=self.abi, CHECKPOINT_FILES=len(self.payload),
                               ARCHIVE_SHA256=m.ci.digest(self.archive),
                               ARCHIVE_BYTES=self.archive.stat().st_size,
                               HERE=self.repo / "tools/lean")
        small.start()
        self.addCleanup(small.stop)

    def exercise_main(self):
        def metadata(argv, **kwargs):
            self.assertEqual(argv[:2], ["gh", "api"])
            body = self.listing if "/artifacts?" in argv[2] else self.run
            return (json.dumps(body) + "\n").encode()

        def operation(argv, stdout, **kwargs):
            if argv[:3] == ["gh", "run", "download"]:
                directory = Path(argv[-1])
                shutil.copyfile(self.archive, directory / "checkpoint.tar.gz")
                (directory / "checkpoint.sha256").write_text(m.ARCHIVE_SHA256 + "  checkpoint.tar.gz\n")
                stdout.write("Synthetic successful download; no network used.\n")
            else:
                self.assertEqual(argv[6], "restore")
                with contextlib.redirect_stdout(stdout):
                    # Exercise the unchanged real restore implementation on two
                    # tiny text files; only compiler identity discovery is mocked.
                    m.ci.restore(self.repo, self.state, Path(argv[7]), argv[9])
            return subprocess.CompletedProcess(argv, 0)

        environment = {"GITHUB_ACTIONS": "true", "GITHUB_REPOSITORY": m.REPOSITORY,
                       "GITHUB_SHA": self.consumer, "RESTORED_ACTIONS_CACHE_KEY": ""}
        argv = ["bootstrap", "--repo", str(self.repo), "--state", str(self.state)]
        with patch.dict(os.environ, environment, clear=True), patch.object(sys, "argv", argv), \
                patch.object(m.ci, "identity", return_value=self.identity), \
                patch.object(m.ci, "output", return_value=self.consumer), \
                patch.object(m.subprocess, "check_output", side_effect=metadata), \
                patch.object(m.subprocess, "run", side_effect=operation), \
                contextlib.redirect_stdout(io.StringIO()):
            m.main()
        return self.state / m.PROVENANCE_NAME

    def test_complete_transport_and_real_restore(self):
        directory = self.exercise_main()
        receipt = m.read_saved_provenance(directory, self.identity, self.consumer)
        self.assertEqual(receipt["status"], "restored")
        self.assertEqual(receipt["restore_exit_code"], 0)
        self.assertEqual(len(list(directory.iterdir())), 8)
        self.assertFalse(any(self.state.glob("portable-download-577a-*")))
        for name, data in self.payload.items():
            self.assertEqual((self.state / name).read_bytes(), data)

    def test_producer_rejections(self):
        for key, wrong in {"head_sha": "0" * 40, "head_branch": "other", "event": "pull_request",
                           "path": ".github/workflows/other.yml", "run_attempt": 2,
                           "status": "in_progress", "conclusion": "failure"}.items():
            with self.subTest(key=key), self.assertRaises(ValueError):
                m.validate_run({**self.run, key: wrong})
        with self.assertRaises(ValueError):
            m.validate_run({**self.run, "head_repository": {"full_name": "other/repo"}})

    def test_artifact_rejections(self):
        for key, wrong in {"id": 0, "expired": True, "size_in_bytes": 1,
                           "digest": "sha256:" + "0" * 64}.items():
            with self.subTest(key=key), self.assertRaises(ValueError):
                m.validate_artifact({"total_count": 1, "artifacts": [{**self.artifact, key: wrong}]})
        for listing in ({"total_count": 2, "artifacts": [self.artifact]},
                        {"total_count": 2, "artifacts": [self.artifact, self.artifact]}):
            with self.assertRaises(ValueError):
                m.validate_artifact(listing)
        other = copy.deepcopy(self.listing)
        other["artifacts"][0]["workflow_run"]["head_sha"] = "0" * 40
        with self.assertRaises(ValueError):
            m.validate_artifact(other)

    def test_identity_and_marker_rejections(self):
        m.validate_identity(self.identity)
        for key, wrong in {"configuration": {}, "compiler_sha256": "0" * 64,
                           "architecture": "aarch64", "lake_version": "other"}.items():
            with self.subTest(key=key), self.assertRaises(ValueError):
                m.validate_identity({**self.identity, key: wrong})
        for key, wrong in {"source_commit": self.consumer, "producer": {},
                           "schema": "other", "acceptance": "proof-accepted",
                           "files_sha256": {}}.items():
            with self.subTest(key=key), self.assertRaises(ValueError):
                m.validate_marker({**self.marker, key: wrong}, self.identity)

    def test_wrong_archive_checksum_creates_no_marker(self):
        destination = self.root / "rejected-marker.json"
        with patch.object(m, "ARCHIVE_SHA256", "0" * 64), self.assertRaises(ValueError):
            m.read_marker(self.archive, destination, self.identity)
        self.assertFalse(destination.exists())
        self.assertEqual(list(self.state.iterdir()), [])

    def test_tampered_receipt_and_failed_command_rejected(self):
        directory = self.exercise_main()
        original = (directory / "receipt.json").read_bytes()
        receipt = json.loads(original)
        receipt["archive_sha256"] = "0" * 64
        m.ci.write_json(directory / "receipt.json", receipt)
        with self.assertRaises(ValueError):
            m.read_saved_provenance(directory, self.identity, self.consumer)
        (directory / "receipt.json").write_bytes(original)
        command = json.loads((directory / "restore-command.json").read_text())
        command["exit_code"] = 1
        m.ci.write_json(directory / "restore-command.json", command)
        receipt = json.loads(original)
        receipt["restore_command_sha256"] = m.ci.digest(directory / "restore-command.json")
        m.ci.write_json(directory / "receipt.json", receipt)
        with self.assertRaises(ValueError):
            m.read_saved_provenance(directory, self.identity, self.consumer)

    def test_exporter_includes_only_small_provenance_and_enforces_fallback_gate(self):
        self.exercise_main()
        exporter_spec = importlib.util.spec_from_file_location(
            "constancy_exporter_under_test", HERE / "continuation_class_constancy_577a_evidence.py")
        exporter = importlib.util.module_from_spec(exporter_spec)
        exporter_spec.loader.exec_module(exporter)
        environment = {"GITHUB_ACTIONS": "true", "PORTABLE_RESTORE_OUTCOME": "success",
                       "RESTORED_CACHE_KEY": ""}
        with patch.object(exporter, "bootstrap", m), patch.dict(os.environ, environment, clear=True):
            block, files = exporter.portable_provenance(self.state, self.identity, self.consumer)
            self.assertTrue(block["used"])
            self.assertEqual(len(files), 8)
            self.assertEqual(set(files), {"portable-bootstrap/" + name for name in m.PROVENANCE_FILES})
            self.assertFalse(any(name.endswith(".tar.gz") for name in files))
            with patch.dict(os.environ, {"RESTORED_CACHE_KEY": "existing-cache"}), self.assertRaises(ValueError):
                exporter.portable_provenance(self.state, self.identity, self.consumer)
            with patch.dict(os.environ, {"PORTABLE_RESTORE_OUTCOME": "skipped"}), self.assertRaises(ValueError):
                exporter.portable_provenance(self.state, self.identity, self.consumer)

    def test_nonempty_actions_cache_blocks_before_metadata(self):
        with patch.dict(os.environ, {"RESTORED_ACTIONS_CACHE_KEY": "existing-cache"}, clear=True), \
                patch.object(sys, "argv", ["bootstrap"]), self.assertRaises(ValueError):
            m.main()
        self.assertEqual(list(self.state.iterdir()), [])

    def test_failure_diagnostic_is_visible_and_bounded(self):
        log = self.root / "failure.log"
        log.write_text("x" * (70 * 1024) + "ACTUAL RESTORE ERROR\n")
        capture = io.StringIO()
        with contextlib.redirect_stderr(capture), self.assertRaises(subprocess.CalledProcessError):
            m.require_success(subprocess.CompletedProcess(["synthetic"], 2), log)
        self.assertIn("ACTUAL RESTORE ERROR", capture.getvalue())
        self.assertLess(len(capture.getvalue()), 64 * 1024 + 200)


if __name__ == "__main__":
    unittest.main(verbosity=2)
