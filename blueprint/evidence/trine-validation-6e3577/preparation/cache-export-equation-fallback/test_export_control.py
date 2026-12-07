"""Synthetic negative tests for transport controls, never proof acceptance."""
import copy
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import tarfile
import tempfile
import unittest
from unittest.mock import patch

import yaml

HERE = Path(__file__).resolve().parent
spec = importlib.util.spec_from_file_location("trine_export", HERE / "export_control.py")
control = importlib.util.module_from_spec(spec)
spec.loader.exec_module(control)


class ProducerTests(unittest.TestCase):
    def setUp(self):
        # Completion is a test fixture only: the real run is still in progress.
        self.run = {
            "id": control.PRODUCER_RUN, "run_attempt": control.PRODUCER_ATTEMPT,
            "repository": {"full_name": control.REPOSITORY},
            "head_repository": {"full_name": control.REPOSITORY},
            "event": "pull_request", "path": control.PRODUCER_CONTROL_PATH,
            "head_sha": control.PRODUCER_HEAD, "status": "completed",
        }
        self.job = {
            "id": control.PRODUCER_JOB, "run_id": control.PRODUCER_RUN,
            "run_attempt": control.PRODUCER_ATTEMPT, "head_sha": control.PRODUCER_HEAD,
            "name": control.PRODUCER_JOB_NAME, "status": "completed", "conclusion": "success",
            "started_at": "2026-12-07T19:45:32Z", "completed_at": "2026-12-07T21:42:15Z",
            "steps": [{"name": "Preserve incremental progress", "status": "completed",
                       "conclusion": "success"}],
        }
        self.log = ("2026-12-07T19:45:58.6502752Z " + json.dumps(control.producer_identity()) +
                    "\n2026-12-07T21:42:11.2862474Z Cache saved with key: " + control.CACHE_KEY + "\n").encode()

    def test_exact_completed_producer(self):
        self.assertEqual(control.check_producer(self.run, self.job, self.log),
                         "2026-12-07T21:42:11.2862474Z")

    def test_incomplete_or_wrong_producer_rejected(self):
        for field, value in [("status", "in_progress"), ("path", ".github/workflows/other.yml"),
                             ("head_sha", "a" * 40), ("run_attempt", 2)]:
            with self.subTest(field=field):
                candidate = {**self.run, field: value}
                with self.assertRaises(ValueError):
                    control.check_producer(candidate, self.job, self.log)

    def test_wrong_job_or_failed_save_rejected(self):
        for field, value in [("id", 1), ("conclusion", "failure"), ("name", "other"),
                             ("head_sha", "a" * 40), ("steps", [])]:
            with self.subTest(field=field):
                with self.assertRaises(ValueError):
                    control.check_producer(self.run, {**self.job, field: value}, self.log)

    def test_changed_logged_control_or_source_rejected(self):
        for old in [control.SOURCE, control.PRODUCER_CONTROL_SHA256, control.PRODUCER_BLOB]:
            with self.subTest(old=old):
                log = self.log.replace(old.encode(), b"a" * len(old))
                with self.assertRaises(ValueError):
                    control.check_producer(self.run, self.job, log)

    def test_missing_duplicate_or_prefix_save_rejected(self):
        save = self.log.splitlines(keepends=True)[1]
        for log in [self.log.replace(save, b""), self.log + save,
                    self.log.replace(control.CACHE_KEY.encode(), (control.CACHE_KEY + "-other").encode()),
                    self.log + self.log.splitlines(keepends=True)[0]]:
            with self.subTest(log=log[-100:]):
                with self.assertRaises(ValueError):
                    control.check_producer(self.run, self.job, log)


class CacheTests(unittest.TestCase):
    def setUp(self):
        self.cache = {"id": 123, "key": control.CACHE_KEY, "ref": control.CACHE_REF,
                      "version": "example-version", "size_in_bytes": 100,
                      "created_at": "2026-12-07T21:42:10Z"}

    def test_exact_cache_metadata(self):
        with patch.object(control, "api", return_value={"total_count": 1,
                                                       "actions_caches": [self.cache]}):
            self.assertEqual(control.cache_metadata(), self.cache)

    def test_foreign_scope_partial_key_duplicate_rejected(self):
        for candidates in [[], [dict(self.cache, ref="refs/heads/main")],
                           [dict(self.cache, key=control.CACHE_KEY + "-other")],
                           [self.cache, self.cache],
                           [self.cache, dict(self.cache, ref="refs/heads/main", version="another-version")]]:
            with self.subTest(candidates=candidates):
                with patch.object(control, "api", return_value={"total_count": len(candidates),
                                                                "actions_caches": candidates}):
                    with self.assertRaises(ValueError):
                        control.cache_metadata()

    def test_pack_round_trip_and_guards(self):
        with tempfile.TemporaryDirectory() as temporary:
            root = Path(temporary)
            state = root / ".lean-ci"
            provenance = state / "cache-export-6e3577/provenance"
            portable = state / "cache-export-6e3577/portable"
            provenance.mkdir(parents=True)
            cachefile = state / "cache" / control.ABI / "sample"
            cachefile.parent.mkdir(parents=True)
            cachefile.write_bytes(b"sample cache bytes")
            (provenance / "compiler-identity.json").write_text(json.dumps(control.EXPECTED_IDENTITY))
            (provenance / "cache-before-restore.json").write_text(json.dumps(self.cache))
            (provenance / "executed-workflow-identity.json").write_text(json.dumps({"test": True}))
            env = {"CACHE_HIT": "true", "CACHE_MATCHED_KEY": control.CACHE_KEY,
                   "CACHE_PRIMARY_KEY": control.CACHE_KEY}

            def fake_pack(command, text):
                self.assertEqual(command[1:3], ["tools/lean/ci.py", "pack"])
                archive = Path(command[-1])
                entry = "cache/" + cachefile.relative_to(state / "cache").as_posix()
                metadata = {
                    "schema": control.EXPECTED_IDENTITY["schema"],
                    "identity": control.EXPECTED_IDENTITY, "source_commit": control.SOURCE,
                    "acceptance": "cache-and-progress-only", "files_sha256": {entry: control.digest(cachefile)},
                    "producer": {key: os.environ.get(key) for key in (
                        "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
                        "GITHUB_WORKFLOW_SHA", "GITHUB_EVENT_NAME", "GITHUB_SHA")},
                }
                with tarfile.open(archive, "w:gz") as tar:
                    data = json.dumps(metadata).encode()
                    member = tarfile.TarInfo("checkpoint.json"); member.size = len(data)
                    tar.addfile(member, io.BytesIO(data))
                    tar.add(cachefile, arcname=entry)
                return json.dumps({"archive": str(archive), "sha256": control.digest(archive),
                                   "bytes": archive.stat().st_size, "files": 1})

            with patch.multiple(control, ROOT=root, STATE=state, PROVENANCE=provenance, PORTABLE=portable), \
                    patch.object(control, "compiler", return_value=copy.deepcopy(control.EXPECTED_IDENTITY)), \
                    patch.object(control, "verify_checkout"), \
                    patch.object(control, "cache_metadata", return_value=self.cache), \
                    patch.object(control.shutil, "disk_usage", return_value=type("Usage", (), {"free": 10**12})()), \
                    patch.object(control.subprocess, "check_output", side_effect=fake_pack), \
                    patch.dict(os.environ, env):
                with patch.dict(os.environ, {"CACHE_HIT": "false"}):
                    with self.assertRaisesRegex(ValueError, "exact fixed key"):
                        control.pack()
                with patch.object(control, "cache_metadata", return_value=dict(self.cache, id=999)):
                    with self.assertRaisesRegex(ValueError, "identity changed"):
                        control.pack()
                with patch.object(control.shutil, "disk_usage", return_value=type("Usage", (), {"free": 0})()):
                    with self.assertRaisesRegex(ValueError, "disk reserve"):
                        control.pack()
                (state / "runs").mkdir()
                with self.assertRaisesRegex(ValueError, "proof run outputs"):
                    control.pack()
                (state / "runs").rmdir()
                control.pack()
                summary = json.loads((provenance / "export-summary.json").read_text())
                self.assertEqual(summary["acceptance"], "dependency-progress-only-no-proof-acceptance")
                self.assertEqual(summary["checkpoint"]["sha256"], control.digest(portable / "checkpoint.tar.gz"))

    def test_inline_source_and_workflow_guards(self):
        path = HERE.parents[1] / "repo/.github/workflows/trine-cache-export-6e3577.yml"
        workflow = yaml.safe_load(path.read_text())
        job = workflow["jobs"]["export"]
        self.assertEqual(workflow["permissions"], {"contents": "read", "actions": "read"})
        self.assertNotEqual(workflow["concurrency"]["group"], "trine-pins-6e3577-${{ github.ref }}")
        self.assertFalse(workflow["concurrency"]["cancel-in-progress"])
        self.assertEqual(job["env"]["SOURCE_SHA"], control.SOURCE)
        self.assertEqual(job["env"]["EXACT_CACHE_KEY"], control.CACHE_KEY)
        restores = [s for s in job["steps"] if s.get("uses") == "actions/cache/restore@v4"]
        self.assertEqual(len(restores), 1)
        self.assertTrue(restores[0]["with"]["fail-on-cache-miss"])
        self.assertNotIn("restore-keys", restores[0]["with"])
        self.assertFalse(any(s.get("uses", "").startswith("actions/cache/save") for s in job["steps"]))
        provenance = [s for s in job["steps"] if s.get("id") == "provenance"]
        self.assertEqual(len(provenance), 1)
        uploads = [s for s in job["steps"] if s.get("uses") == "actions/upload-artifact@v4" and
                   s["with"]["path"].endswith("/provenance")]
        self.assertEqual(len(uploads), 1)
        self.assertEqual(uploads[0]["if"], "always() && steps.provenance.outcome == 'success'")
        inline = job["steps"][2]["run"].split("<<'PY'\n", 1)[1].split("\nPY\n", 1)[0] + "\n"
        self.assertEqual(inline, (HERE / "export_control.py").read_text())


if __name__ == "__main__":
    unittest.main()
