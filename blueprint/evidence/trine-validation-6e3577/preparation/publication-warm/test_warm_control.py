"""Bounded transport fixtures; no network, Lean build, refresh, or promotion."""
import base64
import contextlib
import copy
import importlib.util
import io
import json
import os
from pathlib import Path
import stat
import subprocess
import tarfile
import tempfile
import unittest
from unittest.mock import patch
import warnings
import zipfile

import yaml
import warm_control as control
import render_workflow

HERE = Path(__file__).resolve().parent


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def fixture_pins():
    value = json.loads((HERE / "pins.template.json").read_text())
    for key, entry in value.items():
        if isinstance(entry, str) and entry.startswith("UNRESOLVED"):
            if key == "own_branch":
                value[key] = "codex/publish-trine-equation-20261207-6e3577"
            elif key.endswith("sha256"):
                value[key] = "a" * 64
            elif key.endswith(("commit", "blob")):
                value[key] = "b" * 40
            else:
                value[key] = 1
    return control.validate_pins(value)


def run_job(p, original=False):
    prefix = "producer" if original else "export"
    run = {"id": p[prefix + "_run_id"], "run_attempt": p[prefix + "_attempt"],
           "repository": {"full_name": control.REPOSITORY}, "head_repository": {"full_name": control.REPOSITORY},
           "event": "pull_request", "path": control.PRODUCER_CONTROL_PATH if original else control.EXPORT_CONTROL_PATH,
           "head_sha": p[prefix + "_head_commit"], "status": "completed", "conclusion": "success"}
    job = {"id": p[prefix + "_job_id"], "run_id": run["id"], "run_attempt": run["run_attempt"],
           "head_sha": run["head_sha"], "name": p[prefix + "_job_name"], "status": "completed", "conclusion": "success"}
    return run, job


def check_run(p, run, job):
    control.check_run_job(run, job, p["export_run_id"], p["export_attempt"], p["export_job_id"],
                          p["export_job_name"], p["export_head_commit"], control.EXPORT_CONTROL_PATH)


def checkpoint(path, p, files=None, extra=None, bad_hash=False, link=False):
    files = files or {f"cache/{control.ABI}/JainFirst/Test.olean": b"cache bytes\x00\xff\r\n"}
    inventory = {name: control.sha(data) for name, data in files.items()}
    if bad_hash:
        inventory[next(iter(inventory))] = "0" * 64
    metadata = {"schema": control.IDENTITY["schema"], "identity": control.IDENTITY,
                "source_commit": control.SOURCE, "acceptance": "cache-and-progress-only",
                "files_sha256": inventory,
                "producer": {"GITHUB_REPOSITORY": control.REPOSITORY, "GITHUB_RUN_ID": str(p["export_run_id"]),
                             "GITHUB_RUN_ATTEMPT": str(p["export_attempt"]), "GITHUB_WORKFLOW_SHA": p["export_control_commit"],
                             "GITHUB_EVENT_NAME": "pull_request", "GITHUB_SHA": p["export_event_commit"]}}
    raw = encoded(metadata)
    p["metadata_sha256"] = control.sha(raw); p["cache_files"] = len(files); p["cache_bytes"] = sum(map(len, files.values()))
    with tarfile.open(path, "w:gz") as archive:
        member = tarfile.TarInfo("checkpoint.json"); member.size = len(raw); archive.addfile(member, io.BytesIO(raw))
        for name, data in [*files.items(), *((extra or {}).items())]:
            member = tarfile.TarInfo(name)
            if link:
                member.type = tarfile.SYMTYPE; member.linkname = "../../outside"
                archive.addfile(member)
            else:
                member.size = len(data); archive.addfile(member, io.BytesIO(data))
    p["checkpoint_sha256"] = control.digest(path); p["checkpoint_bytes"] = path.stat().st_size
    return metadata


def provenance(p):
    exported = b"reviewed exporter fixture\n"; original = b"reviewed original fixture\n"; script = b"reviewed script fixture\n"
    p["export_control_sha256"] = control.sha(exported); p["export_control_blob"] = control.blob(exported)
    p["producer_control_sha256"] = control.sha(original); p["producer_control_blob"] = control.blob(original)
    p["export_script_sha256"] = control.sha(script)
    run, job = run_job(p, True)
    key = f"lean-v1-{control.ABI}-{control.SOURCE}-{p['producer_run_id']}-{p['producer_attempt']}"
    cache = {"id": 123, "key": key, "ref": control.EXPORT_REF, "version": "fixture", "created_at": "2026-12-07T22:00:00Z", "size_in_bytes": 100}
    artifact = {"id": p["producer_artifact_id"], "name": f"trine-6e3577-evidence-{control.SOURCE}-{p['producer_attempt']}",
                "expired": False, "workflow_run": {"id": p["producer_run_id"], "head_sha": p["producer_head_commit"]},
                "digest": "sha256:" + p["producer_artifact_sha256"]}
    summary = {"acceptance": "dependency-progress-only-no-proof-acceptance", "source_commit": control.SOURCE,
               "abi": control.ABI, "compiler_identity": control.IDENTITY, "common_driver_sha256": control.EXPORT_PACK_SHA256,
               "metadata_sha256": p["metadata_sha256"], "checkpoint": {"sha256": p["checkpoint_sha256"], "bytes": p["checkpoint_bytes"], "files": p["cache_files"]},
               "unpacked_bytes": p["cache_bytes"], "cache": cache, "original_producer_identity": control.original_identity(p),
               "exporter_identity": control.exporter_identity(p)}
    data = {"executed-workflow.yml": exported, "executed-export-control.py": script,
            "executed-workflow-identity.json": encoded(control.exporter_identity(p)),
            "original-producer-workflow.yml": original, "original-producer-run.json": encoded(run),
            "original-producer-job.json": encoded(job), "original-producer-artifact.json": encoded(artifact),
            "original-producer-identity.json": encoded(control.original_identity(p)),
            "original-producer-log-summary.json": encoded({"identity": control.original_identity(p), "cache_saved_key": key}),
            "cache-before-restore.json": encoded(cache), "cache-after-restore.json": encoded(cache),
            "compiler-identity.json": encoded(control.IDENTITY), "export-summary.json": encoded(summary),
            "portable-artifact.json": encoded({"PORTABLE_ARTIFACT_ID": str(p["portable_artifact_id"]),
                "PORTABLE_ARTIFACT_URL": f"https://github.com/{control.REPOSITORY}/actions/runs/{p['export_run_id']}/artifacts/{p['portable_artifact_id']}",
                "PORTABLE_ARTIFACT_DIGEST": p["portable_zip_sha256"]})}
    p["summary_sha256"] = control.sha(data["export-summary.json"])
    data["inventory.json"] = encoded({"acceptance": "dependency-progress-only-no-proof-acceptance",
                                      "files": {name: {"sha256": control.sha(value), "bytes": len(value)} for name, value in data.items()}})
    return data, exported, original


class PinsAndProvenance(unittest.TestCase):
    def test_unresolved_pins_refuse_before_io(self):
        with self.assertRaisesRegex(ValueError, "Unresolved"):
            control.validate_pins(json.loads((HERE / "pins.template.json").read_text()))
        self.assertEqual(control.validate_pins(fixture_pins())["export_source_commit"], control.SOURCE)

    def test_wrong_owned_branch_source_and_bounds_refuse(self):
        for key, value in [("own_branch", "codex/peer"), ("export_source_commit", "c" * 40),
                           ("portable_zip_bytes", control.MAX_PORTABLE + 1), ("cache_files", True)]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                control.validate_pins(dict(fixture_pins(), **{key: value}))

    def test_completed_exact_exporter_required(self):
        p = fixture_pins(); run, job = run_job(p); check_run(p, run, job)
        for key, value in [("status", "in_progress"), ("head_sha", "c" * 40), ("path", "other.yml"), ("run_attempt", 2)]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                check_run(p, dict(run, **{key: value}), job)
        for key, value in [("status", "in_progress"), ("conclusion", "failure"), ("id", 999), ("name", "peer")]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                check_run(p, run, dict(job, **{key: value}))

    def test_exact_artifact_identity_required(self):
        expected = {"id": 1, "name": "fixture", "expired": False, "workflow_run": {"id": 2, "head_sha": "b" * 40},
                    "digest": "sha256:" + "a" * 64, "size_in_bytes": 100}
        control.check_artifact(expected, 1, "fixture", 2, "b" * 40, "a" * 64, 100)
        for key, value in [("expired", True), ("digest", "sha256:" + "c" * 64), ("size_in_bytes", 101), ("name", "other")]:
            with self.subTest(key=key), self.assertRaises(ValueError):
                control.check_artifact(dict(expected, **{key: value}), 1, "fixture", 2, "b" * 40, "a" * 64, 100)

    def test_provenance_matches_out_of_band_pins(self):
        p = fixture_pins(); data, exported, original = provenance(p)
        self.assertEqual(control.verify_provenance(data, p, exported, original), data["export-summary.json"])
        for name in ["executed-workflow.yml", "executed-export-control.py", "export-summary.json", "original-producer-workflow.yml"]:
            modified = dict(data); modified[name] += b"changed"
            with self.subTest(name=name), self.assertRaises(ValueError):
                control.verify_provenance(modified, p, exported, original)

    def test_duplicate_json_keys_rejected(self):
        with self.assertRaisesRegex(ValueError, "Duplicate"):
            control.json_bytes(b'{"key": 1, "key": 2}')


class Archives(unittest.TestCase):
    def test_existing_partial_download_is_preserved(self):
        with tempfile.TemporaryDirectory() as td:
            target = Path(td) / "artifact.zip"; partial = Path(td) / "artifact.zip.partial"
            partial.write_bytes(b"preserve prior attempt\x00\xff")
            with patch.object(control.subprocess, "Popen") as process, self.assertRaises(FileExistsError):
                control.download(1, target, "a" * 64, 10)
            process.assert_not_called()
            self.assertEqual(partial.read_bytes(), b"preserve prior attempt\x00\xff")
            self.assertFalse(target.exists())

    def test_exact_provenance_zip_and_member_digest(self):
        with tempfile.TemporaryDirectory() as td:
            p = fixture_pins(); data, _, _ = provenance(p); archive = Path(td) / "provenance.zip"
            with zipfile.ZipFile(archive, "w") as z:
                for name, raw in data.items(): z.writestr(name, raw)
            self.assertEqual(control.small_zip(archive), data)
            data["compiler-identity.json"] += b" "
            with zipfile.ZipFile(archive, "w") as z:
                for name, raw in data.items(): z.writestr(name, raw)
            with self.assertRaisesRegex(ValueError, "hash/size"):
                control.small_zip(archive)

    def test_zip_extra_missing_traversal_duplicate_symlink_and_size_refused(self):
        with tempfile.TemporaryDirectory() as td:
            path = Path(td) / "unsafe.zip"
            variants = [[("a", b"x"), ("extra", b"x")], [], [("../a", b"x")], [("a", b"x"), ("a", b"x")]]
            for entries in variants:
                with warnings.catch_warnings():
                    warnings.simplefilter("ignore", UserWarning)
                    with zipfile.ZipFile(path, "w") as z:
                        for name, raw in entries: z.writestr(name, raw)
                with zipfile.ZipFile(path) as z, self.assertRaises(ValueError): control.zip_inventory(z, {"a": 1})
            info = zipfile.ZipInfo("a"); info.create_system = 3; info.external_attr = (stat.S_IFLNK | 0o777) << 16
            with zipfile.ZipFile(path, "w") as z: z.writestr(info, b"x")
            with zipfile.ZipFile(path) as z, self.assertRaisesRegex(ValueError, "Unsafe"): control.zip_inventory(z, {"a": 1})
            with zipfile.ZipFile(path, "w") as z: z.writestr("a", b"xx")
            with zipfile.ZipFile(path) as z, self.assertRaisesRegex(ValueError, "bound"): control.zip_inventory(z, {"a": 1})

    def test_portable_checksum_and_summary_checked(self):
        with tempfile.TemporaryDirectory() as td:
            root = Path(td); p = fixture_pins(); tar = root / "source.tar.gz"; checkpoint(tar, p)
            summary = b'{"fixture":true}\n'; archive = root / "portable.zip"
            with zipfile.ZipFile(archive, "w") as z:
                z.writestr("checkpoint.tar.gz", tar.read_bytes()); z.writestr("producer-summary.json", summary)
                z.writestr("checkpoint.tar.gz.sha256", p["checkpoint_sha256"] + "  checkpoint.tar.gz\n")
            dest = root / "restored.tar.gz"; control.unpack_portable(archive, dest, p, summary)
            self.assertEqual(dest.read_bytes(), tar.read_bytes())
            with self.assertRaisesRegex(ValueError, "summary"):
                control.unpack_portable(archive, root / "bad-summary.tar.gz", p, b"other")
            self.assertFalse((root / "bad-summary.tar.gz").exists())
            with self.assertRaisesRegex(ValueError, "sidecar"):
                control.unpack_portable(archive, root / "bad-hash.tar.gz", dict(p, checkpoint_sha256="0" * 64), summary)
            self.assertFalse((root / "bad-hash.tar.gz").exists())

    def test_header_requires_cache_only_identity_and_exact_metadata(self):
        with tempfile.TemporaryDirectory() as td:
            p = fixture_pins(); path = Path(td) / "checkpoint.tar.gz"; expected = checkpoint(path, p)
            self.assertEqual(control.checkpoint_header(path, p), expected)
            with self.assertRaisesRegex(ValueError, "reviewed bytes"):
                control.checkpoint_header(path, dict(p, metadata_sha256="0" * 64))
            for name in ["runs/proof/strict/A.olean", f"cache/{control.ABI}/../escape", "cache/wrong-abi/A.olean"]:
                checkpoint(path, p, files={name: b"bytes"})
                with self.subTest(name=name), self.assertRaisesRegex(ValueError, "non-cache"):
                    control.checkpoint_header(path, p)

    def test_unchanged_common_restore_verifies_tar_before_cache_mutation(self):
        # Actual observed main restore implementation; only compiler identity is
        # a fixture. No compiler, build, network or custom restore is executed.
        path = HERE / "observed-main-ci.py"
        self.assertEqual(control.digest(path), "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be")
        spec = importlib.util.spec_from_file_location("warm_fixture_common", path)
        common = importlib.util.module_from_spec(spec); spec.loader.exec_module(common)
        with tempfile.TemporaryDirectory() as td, patch.dict(os.environ, {}, clear=True), patch.object(common, "identity", return_value=copy.deepcopy(control.IDENTITY)):
            root = Path(td); state = root / ".lean-ci"; state.mkdir(); p = fixture_pins(); archive = root / "checkpoint.tar.gz"
            expected = checkpoint(archive, p); control.checkpoint_header(archive, p)
            with contextlib.redirect_stdout(io.StringIO()): common.restore(root, state, archive, p["checkpoint_sha256"])
            name = next(iter(expected["files_sha256"])); sentinel = state / name; original = sentinel.read_bytes()
            self.assertEqual(control.sha(original), expected["files_sha256"][name])
            self.assertFalse((state / "runs").exists())
            for kwargs in [{"extra": {"runs/rogue": b"bad"}}, {"bad_hash": True}, {"link": True}]:
                checkpoint(archive, p, **kwargs)
                with self.subTest(kwargs=kwargs), self.assertRaises(ValueError), contextlib.redirect_stdout(io.StringIO()):
                    control.checkpoint_header(archive, p); common.restore(root, state, archive, p["checkpoint_sha256"])
                self.assertEqual(sentinel.read_bytes(), original); self.assertFalse((state / "runs").exists())
                self.assertFalse((root / "outside").exists())


class Workflow(unittest.TestCase):
    def test_template_inline_and_cache_scope_guards(self):
        text = (HERE / "trine-publication-warm-6e3577.template.yml").read_text(); workflow = yaml.safe_load(text)
        self.assertEqual(workflow["permissions"], {"contents": "read", "actions": "read"})
        self.assertNotIn("cache-mode", text)
        job = workflow["jobs"]["warm"]
        self.assertEqual(job["steps"][0]["with"]["fetch-depth"], 0)
        self.assertEqual(job["steps"][0]["with"]["filter"], "blob:none")
        self.assertIn("UNRESOLVED_PUBLICATION_BRANCH", job["if"])
        self.assertIn("head.repo.full_name == github.repository", job["if"])
        self.assertIn("base.ref == 'main'", job["if"])
        run = job["steps"][2]["run"]
        inline = run.split("<<'TRINE_WARM_CONTROL_6E3577'\n", 1)[1].split("\nTRINE_WARM_CONTROL_6E3577\n", 1)[0] + "\n"
        self.assertEqual(inline, (HERE / "warm_control.py").read_text())
        saves = [s for s in job["steps"] if s.get("uses") == "actions/cache/save@v4"]
        self.assertEqual(len(saves), 1); self.assertEqual(saves[0]["with"]["path"], ".lean-ci/cache")
        upload = job["steps"][-1]
        self.assertEqual(upload["if"], "always() && steps.provenance.outcome == 'success'")
        for step in job["steps"]:
            if "run" in step: subprocess.run(["bash", "-n"], input=step["run"], text=True, check=True)

    def test_final_renderer_refuses_unresolved_pins(self):
        with self.assertRaisesRegex(ValueError, "Unresolved"):
            render_workflow.render((HERE / "warm_control.py").read_text(), json.loads((HERE / "pins.template.json").read_text()))

    def test_observed_main_filter_and_restore_prefix(self):
        import fnmatch
        workflow = yaml.safe_load((HERE / "observed-main-lean-ci.yml").read_text()); trigger = workflow.get("on", workflow.get(True))
        paths = trigger["pull_request"]["paths"]
        self.assertFalse(any(fnmatch.fnmatch(control.CONTROL_PATH, pattern) for pattern in paths))
        for name in ["JainFirst/Unconditional/Own/Main.lean", "ci/lean/contributions/own.json"]:
            self.assertTrue(any(fnmatch.fnmatch(name, pattern) for pattern in paths))
        steps = workflow["jobs"]["lean"]["steps"]
        restore = next(s for s in steps if s.get("uses") == "actions/cache/restore@v4")
        self.assertEqual(restore["with"]["restore-keys"].strip(), "lean-v1-${{ steps.cache-key.outputs.key }}-")
        plan = next(s for s in steps if s.get("id") == "plan")["run"]
        self.assertIn('"${#manifests[@]}" -eq 1', plan); self.assertIn("echo 'fresh=true'", plan)


if __name__ == "__main__":
    unittest.main()
