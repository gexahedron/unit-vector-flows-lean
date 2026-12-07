"""Transport/invalidation tests plus a real, tiny Lean build when Lake is installed."""
import hashlib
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

SCRIPT = Path(__file__).with_name("ci.py").resolve()
spec = importlib.util.spec_from_file_location("lean_ci", SCRIPT)
ci = importlib.util.module_from_spec(spec)
spec.loader.exec_module(ci)


class Fixture(unittest.TestCase):
    def setUp(self):
        self.tmp = tempfile.TemporaryDirectory()
        self.addCleanup(self.tmp.cleanup)
        self.root = Path(self.tmp.name).resolve()
        self.repo = self.root / "project"
        self.repo.mkdir()
        (self.repo / "JainFirst").mkdir()
        (self.repo / "JainFirst.lean").write_text("import JainFirst.Base\n")
        (self.repo / "JainFirst/Base.lean").write_text("def exampleValue : Nat := 7\n")
        for name in ci.CONFIGS:
            (self.repo / name).write_text("{}" if name.endswith(".json") else "test\n")
        self.state = self.repo / ".lean-ci"
        self.state.mkdir()
        self.ident = {"schema": ci.SCHEMA, "toolchain": "test", "platform": "test"}
        self.identity_patch = patch.object(ci, "identity", return_value=self.ident)
        self.identity_patch.start()
        self.addCleanup(self.identity_patch.stop)
        self.env_patch = patch.dict(os.environ, {}, clear=False)
        self.env_patch.start()
        os.environ.pop("JAIN_LEAN_CACHE", None)
        self.addCleanup(self.env_patch.stop)
        self.git("init", "-q")
        self.git("add", ".")
        self.git("-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                 "commit", "-qm", "base")

    def git(self, *args):
        return subprocess.check_output(["git", *args], cwd=self.repo, text=True).strip()

    def seed(self):
        path = self.state / "cache" / ci.abi_key(self.ident) / "artifacts" / "sample"
        path.parent.mkdir(parents=True)
        path.write_bytes(b"compiled sample")
        return path

    def test_metadata_only_does_not_request_whole_project(self):
        (self.repo / "README.md").write_text("docs")
        self.git("add", "README.md")
        self.assertEqual(ci.plan(self.repo, base="HEAD")["roots"], [])

    def test_changed_module_is_included_even_if_manifest_omits_it(self):
        (self.repo / "JainFirst/Base.lean").write_text("def exampleValue : Nat := 8\n")
        (self.repo / "JainFirst/Audit.lean").write_text("import JainFirst.Base\n")
        manifest = self.root / "contribution.json"
        manifest.write_text(json.dumps({"action": "test", "roots": [],
                                        "audits": ["JainFirst.Audit"]}))
        value = ci.plan(self.repo, base="HEAD", contribution=manifest)
        self.assertEqual(value["roots"], ["JainFirst.Audit", "JainFirst.Base"])

    def test_delete_or_configuration_change_requires_full_build(self):
        (self.repo / "JainFirst/Base.lean").unlink()
        self.assertTrue(ci.plan(self.repo, base="HEAD")["whole_project"])
        self.git("checkout", "--", "JainFirst/Base.lean")
        (self.repo / "lakefile.toml").write_text("changed")
        self.assertEqual(ci.plan(self.repo, base="HEAD")["roots"], ["JainFirst"])

    def test_rename_checks_unchanged_consumers_of_old_module(self):
        self.git("mv", "JainFirst/Base.lean", "JainFirst/Renamed.lean")
        self.assertTrue(ci.plan(self.repo, base="HEAD")["whole_project"])

    def test_source_edit_invalidates_a_plan(self):
        value = ci.plan(self.repo, roots=["JainFirst.Base"])
        (self.repo / "JainFirst/Base.lean").write_text("edited")
        with self.assertRaisesRegex(ValueError, "Sources changed"):
            ci.check_sources(self.repo, value)

    def test_roundtrip_shared_cache_and_progress(self):
        os.environ["JAIN_LEAN_CACHE"] = str(self.root / "shared")
        path = ci.cache_root(self.state) / ci.abi_key(self.ident) / "artifacts" / "sample"
        path.parent.mkdir(parents=True)
        path.write_bytes(b"compiled sample")
        ci.write_json(self.state / "runs/one/summary.json", {"status": "failed"})
        archive = self.root / "checkpoint.tar.gz"
        ci.pack(self.repo, self.state, archive)
        path.unlink()
        other = self.root / "new-chat"
        other.mkdir()
        ci.restore(self.repo, other, archive, ci.digest(archive))
        self.assertEqual(path.read_bytes(), b"compiled sample")
        self.assertEqual(json.loads((other / "runs/one/summary.json").read_text())["status"],
                         "failed")

    def test_checksum_or_platform_mismatch_does_not_restore(self):
        self.seed()
        archive = self.root / "checkpoint.tar.gz"
        ci.pack(self.repo, self.state, archive)
        with self.assertRaisesRegex(ValueError, "checksum"):
            ci.restore(self.repo, self.state, archive, "0" * 64)
        with patch.object(ci, "identity", return_value={**self.ident, "platform": "other"}):
            with self.assertRaisesRegex(ValueError, "mismatch"):
                ci.restore(self.repo, self.state, archive)

    def test_malicious_path_is_rejected_before_writing(self):
        archive = self.root / "malicious.tar.gz"
        payload = b"bad"
        path = "runs/../../outside"
        metadata = {"schema": ci.SCHEMA, "identity": self.ident,
                    "files_sha256": {path: hashlib.sha256(payload).hexdigest()}}
        with tarfile.open(archive, "w:gz") as tar:
            for name, data in [("checkpoint.json", json.dumps(metadata).encode()), (path, payload)]:
                member = tarfile.TarInfo(name)
                member.size = len(data)
                tar.addfile(member, io.BytesIO(data))
        with self.assertRaisesRegex(ValueError, "Disallowed"):
            ci.restore(self.repo, self.state, archive)
        self.assertFalse((self.root / "outside").exists())

    def test_corrupt_member_does_not_partially_restore(self):
        archive = self.root / "corrupt.tar.gz"
        name = f"cache/{ci.abi_key(self.ident)}/artifact"
        metadata = {"schema": ci.SCHEMA, "identity": self.ident,
                    "files_sha256": {name: "0" * 64}}
        with tarfile.open(archive, "w:gz") as tar:
            for filename, data in [("checkpoint.json", json.dumps(metadata).encode()), (name, b"bad")]:
                member = tarfile.TarInfo(filename)
                member.size = len(data)
                tar.addfile(member, io.BytesIO(data))
        with self.assertRaisesRegex(ValueError, "checksum"):
            ci.restore(self.repo, self.state, archive)
        self.assertFalse((self.state / name).exists())

    def test_checkpoint_retains_latest_run_without_copying_old_outputs(self):
        ci.write_json(self.state / "runs/100/summary.json", {"status": "failed"})
        ci.write_json(self.state / "runs/200/summary.json", {"status": "passed"})
        archive = self.root / "checkpoint.tar.gz"
        ci.pack(self.repo, self.state, archive)
        with tarfile.open(archive) as tar:
            self.assertIn("runs/200/summary.json", tar.getnames())
            self.assertNotIn("runs/100/summary.json", tar.getnames())
        self.assertTrue((self.state / "runs/100/summary.json").exists())

    def test_worker_gate_serializes_compilers(self):
        executable = self.root / "compiler"
        events = self.root / "events"
        executable.write_text(
            "#!/usr/bin/env python3\nimport os,time\n"
            "p=os.environ['TEST_EVENTS']\n"
            "with open(p,'a') as f: f.write('start '+str(time.monotonic())+'\\n')\n"
            "time.sleep(0.1)\n"
            "with open(p,'a') as f: f.write('end '+str(time.monotonic())+'\\n')\n")
        executable.chmod(0o755)
        env = os.environ.copy()
        env.update(JAIN_REAL_LEAN=str(executable), JAIN_LEAN_SLOTS=str(self.root / "slots"),
                   JAIN_LEAN_JOBS="1", JAIN_LEAN_MEMORY_MIB="1000", TEST_EVENTS=str(events))
        children = [subprocess.Popen([sys.executable, str(SCRIPT.with_name("lean_gate.py")), "test.lean"],
                                    env=env) for _ in range(3)]
        for child in children:
            self.assertEqual(child.wait(timeout=10), 0)
        active = 0
        for event in events.read_text().splitlines():
            active += 1 if event.startswith("start") else -1
            self.assertIn(active, (0, 1))
        self.assertEqual(active, 0)


@unittest.skipUnless(shutil.which("lake") and shutil.which("lean"), "Lake/Lean not installed")
class RealLean(unittest.TestCase):
    def test_cold_restore_invalidation_and_fresh_audit(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            repo = root / "proof"
            (repo / "JainFirst").mkdir(parents=True)
            toolchain = SCRIPT.parents[2] / "lean-toolchain"
            (repo / "lean-toolchain").write_text(toolchain.read_text())
            (repo / "lakefile.toml").write_text('name = "cache_test"\n[[lean_lib]]\nname = "JainFirst"\n')
            base = repo / "JainFirst/Base.lean"
            base.write_text("module\nnamespace JainFirst\n@[expose] public def value : Nat := 7\nend JainFirst\n")
            result = repo / "JainFirst/Result.lean"
            result.write_text("module\npublic import JainFirst.Base\nnamespace JainFirst\n"
                              "public theorem value_positive : 0 < value := by decide\nend JainFirst\n")
            audit = repo / "JainFirst/Audit.lean"
            audit.write_text("module\npublic import JainFirst.Result\n#print axioms JainFirst.value_positive\n")
            (repo / "JainFirst.lean").write_text("import JainFirst.Audit\n")
            for command in (["git", "init", "-q"], ["git", "add", "."],
                            ["git", "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                             "commit", "-qm", "initial"], ["lake", "--keep-toolchain", "env", "true"]):
                subprocess.run(command, cwd=repo, check=True, capture_output=True)
            manifest = repo / "contribution.json"
            manifest.write_text(json.dumps({"action": "tiny-test",
                "roots": ["JainFirst.Base", "JainFirst.Result"], "audits": ["JainFirst.Audit"]}))
            env = os.environ.copy()
            env.pop("JAIN_LEAN_CACHE", None)

            def command(*args, success=True, project=repo):
                process = subprocess.run([sys.executable, str(SCRIPT), "--repo", str(project), *args],
                    cwd=project, env=env, text=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
                if success and process.returncode:
                    self.fail(process.stdout)
                return process

            def replan():
                command("plan", "--contribution", str(manifest))

            replan()
            first = command("build", "--plan", str(repo / ".lean-ci/plan.json"))
            self.assertIn("Built JainFirst.Base", first.stdout)
            archive = root / "checkpoint.tar.gz"
            command("pack", str(archive))
            shutil.rmtree(repo / ".lake/build")
            shutil.rmtree(repo / ".lean-ci")
            command("restore", str(archive), "--sha256", ci.digest(archive))
            replan()
            warm = command("build", "--plan", str(repo / ".lean-ci/plan.json"))
            self.assertNotIn("Built JainFirst.Base", warm.stdout)
            other = root / "new-checkout"
            shutil.copytree(repo, other, ignore=shutil.ignore_patterns(".lake", ".lean-ci"))
            command("restore", str(archive), project=other)
            command("plan", "--contribution", str(other / "contribution.json"), project=other)
            cross_checkout = command("build", "--plan", str(other / ".lean-ci/plan.json"), project=other)
            self.assertNotIn("Built JainFirst.Base", cross_checkout.stdout)
            # A broken leaf must preserve the reusable dependency.
            result.write_text(result.read_text().replace("by decide", "by exact missingProof"))
            replan()
            failed = command("build", "--plan", str(repo / ".lean-ci/plan.json"), success=False)
            self.assertNotEqual(failed.returncode, 0)
            self.assertNotIn("Built JainFirst.Base", failed.stdout)
            result.write_text(result.read_text().replace("by exact missingProof", "by decide"))
            base.write_text(base.read_text().replace(":= 7", ":= 8"))
            replan()
            final = command("build", "--plan", str(repo / ".lean-ci/plan.json"), "--fresh")
            self.assertIn("Built JainFirst.Base", final.stdout)
            self.assertIn("Built JainFirst.Result", final.stdout)
            latest = json.loads((repo / ".lean-ci/latest.json").read_text())
            records = json.loads((Path(latest["run"]) / "strict-results.json").read_text())["records"]
            self.assertEqual(len(records), 3)
            self.assertTrue(all(r["status"] == "passed" and r["inputs_stable"] for r in records))
            self.assertTrue(all("-DwarningAsError=true" in r["command"] for r in records))


if __name__ == "__main__":
    unittest.main()
