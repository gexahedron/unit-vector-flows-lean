"""Transport/invalidation tests plus a real, tiny Lean build when Lake is installed."""
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import shutil
import signal
import subprocess
import sys
import tarfile
import tempfile
import time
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

    def test_diverged_base_ignores_incoming_sources_but_keeps_topic_and_local_edits(self):
        common = self.git("rev-parse", "HEAD")
        self.git("checkout", "-qb", "incoming-main")
        (self.repo / "JainFirst/Incoming.lean").write_text("def incomingValue : Nat := 9\n")
        (self.repo / "lakefile.toml").write_text("incoming configuration\n")
        self.git("add", "JainFirst/Incoming.lean", "lakefile.toml")
        self.git("-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                 "commit", "-qm", "incoming main changes")
        incoming = self.git("rev-parse", "HEAD")
        self.git("checkout", "-qb", "topic", common)
        (self.repo / "README.md").write_text("topic infrastructure only\n")
        self.git("add", "README.md")
        self.git("-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                 "commit", "-qm", "topic metadata")
        value = ci.plan(self.repo, base=incoming)
        self.assertEqual(value["roots"], [])
        self.assertFalse(value["whole_project"])
        self.assertNotIn("JainFirst/Incoming.lean", value["changed_paths"])
        self.assertNotIn("lakefile.toml", value["changed_paths"])
        # Uncommitted and committed topic changes must still be checked.
        (self.repo / "JainFirst/Base.lean").write_text("def exampleValue : Nat := 8\n")
        self.assertEqual(ci.plan(self.repo, base=incoming)["roots"], ["JainFirst.Base"])
        self.git("add", "JainFirst/Base.lean")
        self.git("-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                 "commit", "-qm", "topic source")
        self.assertEqual(ci.plan(self.repo, base=incoming)["roots"], ["JainFirst.Base"])
        (self.repo / "JainFirst/Base.lean").unlink()
        self.assertTrue(ci.plan(self.repo, base=incoming)["whole_project"])
        self.git("checkout", "--", "JainFirst/Base.lean")
        (self.repo / "lakefile.toml").write_text("topic configuration\n")
        self.assertTrue(ci.plan(self.repo, base=incoming)["whole_project"])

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
        self.assertEqual(ci.plan(self.repo, base="HEAD")["roots"], ["JainFirst", "JainFirst.Base"])

    def test_rename_checks_unchanged_consumers_of_old_module(self):
        self.git("mv", "JainFirst/Base.lean", "JainFirst/Renamed.lean")
        self.assertTrue(ci.plan(self.repo, base="HEAD")["whole_project"])

    def test_whole_project_includes_unchanged_nonumbrella_modules(self):
        dependency = self.repo / "JainFirst/HiddenDependency.lean"
        consumer = self.repo / "JainFirst/HiddenConsumer.lean"
        dependency.write_text("def hiddenValue : Nat := 7\n")
        consumer.write_text("import JainFirst.HiddenDependency\n")
        self.git("add", "JainFirst/HiddenDependency.lean", "JainFirst/HiddenConsumer.lean")
        self.git("-c", "user.name=Test", "-c", "user.email=test@example.invalid",
                 "commit", "-qm", "independent modules outside the umbrella")
        # An explicitly requested new/untracked root remains part of --all.
        explicit = self.repo / "JainFirst/ExplicitNew.lean"
        explicit.write_text("def explicitValue : Nat := 1\n")
        value = ci.plan(self.repo, roots=["JainFirst.ExplicitNew"], all_modules=True)
        self.assertEqual(value["roots"], ["JainFirst", "JainFirst.Base",
            "JainFirst.ExplicitNew", "JainFirst.HiddenConsumer", "JainFirst.HiddenDependency"])
        (self.repo / "lakefile.toml").write_text("changed\n")
        configured = ci.plan(self.repo, base="HEAD")
        self.assertIn("JainFirst.HiddenConsumer", configured["roots"])
        self.git("checkout", "--", "lakefile.toml")
        dependency.unlink()
        deleted = ci.plan(self.repo, base="HEAD")
        self.assertTrue(deleted["whole_project"])
        self.assertIn("JainFirst.HiddenConsumer", deleted["roots"])
        self.assertNotIn("JainFirst.HiddenDependency", deleted["roots"])

    def test_source_edit_invalidates_a_plan(self):
        value = ci.plan(self.repo, roots=["JainFirst.Base"])
        (self.repo / "JainFirst/Base.lean").write_text("edited")
        with self.assertRaisesRegex(ValueError, "Sources changed"):
            ci.check_sources(self.repo, value)

    def compiled(self, name, data=b"cached dependency"):
        path = self.repo / ".lake/build/lib/lean" / name
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
        return path

    def test_fresh_namespace_excludes_all_owned_outputs_and_preserves_dependencies(self):
        suffixes = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".trace", ".future-part")
        original = {"JainFirst/Base" + s: self.compiled("JainFirst/Base" + s, b"owned cache")
                    for s in suffixes}
        inherited = {"JainFirst/Shared" + s: self.compiled("JainFirst/Shared" + s) for s in suffixes}
        inherited["JainFirst/BaseExtra.olean"] = self.compiled("JainFirst/BaseExtra.olean")
        inherited["JainFirst/Base/Child.olean"] = self.compiled("JainFirst/Base/Child.olean")
        original["JainFirst.olean"] = self.compiled("JainFirst.olean", b"owned umbrella")
        before = {name: ci.digest(path) for name, path in {**original, **inherited}.items()}
        run = self.state / "runs/strict-test"
        fresh = run / "strict"
        with ci.fresh_project_namespace(self.repo, run, ["JainFirst.Base", "JainFirst"]) as borrowed:
            self.assertEqual({str(Path(p).relative_to(fresh)) for p in borrowed}, set(inherited))
            self.assertTrue(all(not (fresh / name).exists() for name in original))
            self.assertTrue(all((fresh / name).read_bytes() == path.read_bytes()
                                for name, path in inherited.items()))
            (fresh / "JainFirst/Base.olean").write_bytes(b"fresh checked output")
        self.assertEqual((fresh / "JainFirst/Base.olean").read_bytes(), b"fresh checked output")
        self.assertTrue(all(not (fresh / name).exists() for name in inherited))
        self.assertEqual(before, {name: ci.digest(path) for name, path in {**original, **inherited}.items()})
        ci.write_json(run / "plan.json", ci.plan(self.repo, roots=["JainFirst.Base", "JainFirst"]))
        archive = self.root / "fresh-checkpoint.tar.gz"
        ci.pack(self.repo, self.state, archive)
        with tarfile.open(archive, "r:gz") as tar:
            names = tar.getnames()
        self.assertIn("runs/strict-test/strict/JainFirst/Base.olean", names)
        self.assertFalse(any("Shared." in name or "BaseExtra." in name for name in names))

    def test_checkpoint_filters_borrowed_outputs_left_by_killed_strict_worker(self):
        run = self.state / "runs/killed-strict"
        private = run / "strict"
        (private / "JainFirst/Base").mkdir(parents=True)
        value = ci.plan(self.repo, roots=["JainFirst.Base", "JainFirst"])
        ci.write_json(run / "plan.json", value)
        ci.write_json(run / "summary.json", {"status": "interrupted-or-invalidated", "plan": value})
        # Simulate SIGKILL during seeding, before provenance or finally cleanup.
        for name in ("JainFirst/Base.olean", "JainFirst/Base.olean.private", "JainFirst.olean"):
            (private / name).write_bytes(b"owned output")
        for name in ("JainFirst/Shared.olean", "JainFirst/Shared.olean.server",
                     "JainFirst/BaseExtra.olean", "JainFirst/Base/Child.olean"):
            source = self.compiled(name)
            os.link(source, private / name)
        archive = self.root / "killed-checkpoint.tar.gz"
        ci.pack(self.repo, self.state, archive)
        with tarfile.open(archive, "r:gz") as tar:
            strict_names = {n.removeprefix("runs/killed-strict/strict/") for n in tar.getnames()
                            if n.startswith("runs/killed-strict/strict/")}
        self.assertEqual(strict_names, {"JainFirst/Base.olean", "JainFirst/Base.olean.private", "JainFirst.olean"})
        # Packaging is read-only: it does not delete crash evidence or cache files.
        self.assertTrue((private / "JainFirst/Shared.olean").is_file())
        self.assertTrue((self.repo / ".lake/build/lib/lean/JainFirst/Shared.olean").is_file())

    def test_fresh_namespace_cleans_borrowed_files_on_failure(self):
        source = self.compiled("JainFirst/Shared.olean")
        run = self.state / "runs/failed-strict"
        with self.assertRaisesRegex(RuntimeError, "compiler failed"):
            with ci.fresh_project_namespace(self.repo, run, ["JainFirst.Base"]):
                self.assertTrue((run / "strict/JainFirst/Shared.olean").is_file())
                raise RuntimeError("compiler failed")
        self.assertFalse((run / "strict/JainFirst/Shared.olean").exists())
        self.assertEqual(source.read_bytes(), b"cached dependency")
        # A repeated strict attempt may not inherit old owned outputs.
        with self.assertRaises(FileExistsError):
            with ci.fresh_project_namespace(self.repo, run, ["JainFirst.Base"]):
                self.fail("A previous private namespace was reused")

    def test_namespace_seed_cleans_a_link_if_hashing_fails(self):
        source = self.compiled("JainFirst/Shared.olean")
        run = self.state / "runs/hash-failure"
        with patch.object(ci, "digest", side_effect=OSError("read failure")):
            with self.assertRaisesRegex(OSError, "read failure"):
                with ci.fresh_project_namespace(self.repo, run, ["JainFirst.Base"]):
                    self.fail("A failing seed was accepted")
        self.assertFalse((run / "strict/JainFirst/Shared.olean").exists())
        self.assertEqual(source.read_bytes(), b"cached dependency")

    def test_namespace_seed_copies_when_hardlinks_cross_filesystems(self):
        source = self.compiled("JainFirst/Shared.olean")
        run = self.state / "runs/cross-device"
        with patch.object(ci.os, "link", side_effect=OSError(ci.errno.EXDEV, "different device")):
            with ci.fresh_project_namespace(self.repo, run, ["JainFirst.Base"]):
                target = run / "strict/JainFirst/Shared.olean"
                self.assertEqual(target.read_bytes(), source.read_bytes())
                self.assertNotEqual(target.stat().st_ino, source.stat().st_ino)
        self.assertFalse(target.exists())

    def test_dependency_snapshot_detects_companion_changes_and_additions(self):
        main = self.compiled("JainFirst/Shared.olean")
        companion = self.compiled("JainFirst/Shared.olean.private", b"private environment")
        before = ci.dependency_artifacts(self.repo, [str(main)])
        self.assertEqual(set(before), {str(main), str(companion)})
        companion.write_bytes(b"changed private environment")
        self.assertNotEqual(before, ci.dependency_artifacts(self.repo, [str(main)]))
        companion.write_bytes(b"private environment")
        self.compiled("JainFirst/Shared.olean.server", b"server environment")
        self.assertNotEqual(before, ci.dependency_artifacts(self.repo, [str(main)]))

    def test_strict_check_rejects_replaced_inherited_companion(self):
        self.compiled("JainFirst/Base.olean", b"owned cache")
        self.compiled("JainFirst/Shared.olean")
        companion = self.compiled("JainFirst/Shared.olean.private", b"old private environment")
        value = ci.plan(self.repo, roots=["JainFirst.Base"])
        plan = self.state / "plan.json"
        ci.write_json(plan, value)
        run = self.state / "runs/replaced-input"

        def compile_then_replace(*args):
            self.assertFalse((run / "strict/JainFirst/Base.olean").exists())
            replacement = companion.with_suffix(".replacement")
            replacement.write_bytes(b"new private environment")
            replacement.replace(companion)
            return 0

        with patch.object(ci, "_strict_check_seeded", side_effect=compile_then_replace):
            self.assertEqual(ci.strict_check(self.repo, self.state, plan, run, 1000), 1)
        self.assertFalse(json.loads((run / "strict-inherited.json").read_text())["inputs_stable"])
        self.assertFalse((run / "strict/JainFirst/Shared.olean.private").exists())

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

    def test_noncanonical_members_do_not_overwrite_authenticated_staging(self):
        prefix = f"cache/{ci.abi_key(self.ident)}/artifacts/"
        for canonical, alias in [(prefix + "item", prefix + "./item"),
                                 ("runs/one/summary.json", "runs//one/summary.json")]:
            with self.subTest(alias=alias):
                archive = self.root / "aliases.tar.gz"
                payloads = [(canonical, b"first"), (alias, b"second")]
                metadata = {"schema": ci.SCHEMA, "identity": self.ident,
                            "files_sha256": {name: hashlib.sha256(data).hexdigest()
                                             for name, data in payloads}}
                with tarfile.open(archive, "w:gz") as tar:
                    for name, data in [("checkpoint.json", json.dumps(metadata).encode()),
                                       *payloads]:
                        member = tarfile.TarInfo(name)
                        member.size = len(data)
                        tar.addfile(member, io.BytesIO(data))
                with self.assertRaisesRegex(ValueError, "Disallowed"):
                    ci.restore(self.repo, self.state, archive, ci.digest(archive))
                self.assertFalse((self.state / canonical).exists())

    def test_reserved_metadata_cannot_be_a_payload_member(self):
        archive = self.root / "reserved.tar.gz"
        metadata = {"schema": ci.SCHEMA, "identity": self.ident,
                    "files_sha256": {"checkpoint.json": "0" * 64}}
        with tarfile.open(archive, "w:gz") as tar:
            data = json.dumps(metadata).encode()
            member = tarfile.TarInfo("checkpoint.json")
            member.size = len(data)
            tar.addfile(member, io.BytesIO(data))
        with self.assertRaisesRegex(ValueError, "Invalid checkpoint file inventory"):
            ci.restore(self.repo, self.state, archive, ci.digest(archive))
        self.assertFalse((self.state / "checkpoint.json").exists())

    def test_checkpoint_retains_latest_run_without_copying_old_outputs(self):
        ci.write_json(self.state / "runs/100/summary.json", {"status": "failed"})
        ci.write_json(self.state / "runs/200/summary.json", {"status": "passed"})
        archive = self.root / "checkpoint.tar.gz"
        ci.pack(self.repo, self.state, archive)
        with tarfile.open(archive) as tar:
            self.assertIn("runs/200/summary.json", tar.getnames())
            self.assertNotIn("runs/100/summary.json", tar.getnames())
        self.assertTrue((self.state / "runs/100/summary.json").exists())

    def test_sigterm_cleans_nested_audit_and_compiler_process_groups(self):
        driver = self.root / "driver.py"
        driver.write_text(
            "import importlib.util,os,pathlib,signal,subprocess,sys\n"
            "script,root,role=sys.argv[1:]\n"
            "spec=importlib.util.spec_from_file_location('ci_driver',script)\n"
            "ci=importlib.util.module_from_spec(spec);spec.loader.exec_module(ci)\n"
            "signal.signal(signal.SIGTERM,getattr(ci,'terminate_cli',signal.SIG_DFL))\n"
            "root=pathlib.Path(root);(root/(role+'.pid')).write_text(str(os.getpid()))\n"
            "if role=='outer':\n"
            " command=[sys.executable,__file__,script,str(root),'audit']\n"
            "else:\n"
            " command=[sys.executable,'-c',\"import os,pathlib,time; pathlib.Path(\"+"
            "repr(str(root/'compiler.pid'))+\").write_text(str(os.getpid())); time.sleep(60)\"]\n"
            "sys.exit(ci.run_logged(command,root,os.environ.copy(),root/(role+'.log')))\n")
        process = subprocess.Popen([sys.executable, str(driver), str(SCRIPT), str(self.root), "outer"],
                                   stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL,
                                   start_new_session=True)
        try:
            deadline = time.monotonic() + 5
            while not (self.root / "compiler.pid").exists() and time.monotonic() < deadline:
                self.assertIsNone(process.poll(), "Nested audit driver exited before its compiler started")
                time.sleep(0.01)
            self.assertTrue((self.root / "compiler.pid").exists())
            process.terminate()
            self.assertEqual(process.wait(timeout=10), 143)
            for role in ("audit", "compiler"):
                pid = int((self.root / (role + ".pid")).read_text())
                with self.assertRaises(ProcessLookupError):
                    os.kill(pid, 0)
        finally:
            for role in ("compiler", "audit", "outer"):
                marker = self.root / (role + ".pid")
                if marker.exists():
                    try:
                        os.killpg(int(marker.read_text()), signal.SIGKILL)
                    except ProcessLookupError:
                        pass
            if process.poll() is None:
                process.kill()
            process.wait(timeout=5)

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
            shared = repo / "JainFirst/Shared.lean"
            shared.write_text("module\nnamespace JainFirst\n@[expose] public def sharedOffset : Nat := 0\nend JainFirst\n")
            base = repo / "JainFirst/Base.lean"
            base.write_text("module\npublic import JainFirst.Shared\nnamespace JainFirst\n"
                            "@[expose] public def value : Nat := 7 + sharedOffset\nend JainFirst\n")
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
            # Shared is deliberately absent from the owned manifest. Its actual
            # namespace must remain visible after owned outputs create JainFirst.
            run = Path(latest["run"])
            inherited = json.loads((run / "strict-inherited.json").read_text())
            self.assertTrue(inherited["inputs_stable"])
            self.assertTrue(any(p.endswith("JainFirst/Shared.olean") for p in inherited["borrowed"]))
            base_record = next(r for r in records if r["module"] == "JainFirst.Base")
            for path in (repo / ".lake/build/lib/lean/JainFirst").glob("Shared.*"):
                if path.is_file():
                    private = run / "strict/JainFirst" / path.name
                    self.assertIn(str(private), base_record["imports_sha256"])
                    self.assertFalse(private.exists())
            command("pack", str(root / "fresh-checkpoint.tar.gz"))


if __name__ == "__main__":
    unittest.main()
