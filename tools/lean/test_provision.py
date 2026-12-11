"""Fail-closed local cache provisioning, using only tiny scratch Git checkouts."""
import contextlib
import ctypes
import errno
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path
import platform
import shutil
import subprocess
import sys
import tempfile
import unittest
from unittest.mock import Mock, patch


SCRIPT = Path(__file__).with_name("provision.py").resolve()
# Personal Git instrumentation can launch background work in scratch repositories.
# Use the system binary for fixture creation; production Git probes stay intact.
GIT = shutil.which("git") or "git"
if ".git-ai" in Path(GIT).parts and Path("/usr/bin/git").is_file():
    GIT = "/usr/bin/git"
spec = importlib.util.spec_from_file_location("lean_provision", SCRIPT)
provision = importlib.util.module_from_spec(spec)
sys.path.insert(0, str(SCRIPT.parent))
try:
    spec.loader.exec_module(provision)
finally:
    sys.path.pop(0)


def git(repo, *args):
    return subprocess.check_output(
        [GIT, "-c", "core.hooksPath=/dev/null", "-c", "maintenance.auto=false",
         "-c", "gc.auto=0", "-C", str(repo), *args],
        text=True, stderr=subprocess.STDOUT,
    ).strip()


def commit(repo):
    git(repo, "add", ".")
    git(repo, "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
        "commit", "-qm", "fixture")


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


class Provisioning(unittest.TestCase):
    def setUp(self):
        self.git_environment = patch.dict(os.environ, {
            "GIT_CONFIG_GLOBAL": os.devnull,
            "GIT_CONFIG_NOSYSTEM": "1",
            "GIT_CONFIG_COUNT": "2",
            "GIT_CONFIG_KEY_0": "maintenance.auto",
            "GIT_CONFIG_VALUE_0": "false",
            "GIT_CONFIG_KEY_1": "gc.auto",
            "GIT_CONFIG_VALUE_1": "0",
        })
        self.git_environment.start()
        self.addCleanup(self.git_environment.stop)
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name).resolve()
        self.source = self.root / "producer"
        (self.source / "JainFirst").mkdir(parents=True)
        (self.source / "JainFirst/Base.lean").write_text("def fixtureValue : Nat := 7\n")
        (self.source / "lean-toolchain").write_text("fixture-toolchain\n")
        (self.source / "lakefile.toml").write_text('name = "fixture"\n')
        (self.source / ".gitignore").write_text(".lake/\n.lean-ci/\n")
        (self.source / "tools/lean").mkdir(parents=True)
        (self.source / "tools/lean/ci.py").write_text("# immutable compiler-driver sentinel\n")
        (self.source / "tools/lean/lean_gate.py").write_text("# immutable gate sentinel\n")
        self.package = self.source / ".lake/packages/TinyDep"
        self.package.mkdir(parents=True)
        (self.package / "Dep.lean").write_text("def dependencyValue : Nat := 1\n")
        (self.package / ".gitignore").write_text(".lake/\n")
        git(self.package, "init", "-q")
        commit(self.package)
        self.revision = git(self.package, "rev-parse", "HEAD")
        self.manifest = {"packagesDir": ".lake/packages", "packages": [{
            "name": "TinyDep", "type": "git", "rev": self.revision, "subDir": None,
        }]}
        (self.source / "lake-manifest.json").write_text(json.dumps(self.manifest))
        self.package_output = self.package / ".lake/build/lib/lean/Dep.olean"
        self.package_output.parent.mkdir(parents=True)
        self.package_output.write_bytes(b"tiny dependency compiler output\x00")
        self.project_output = self.source / ".lake/build/lib/lean/JainFirst/Base.olean"
        self.project_output.parent.mkdir(parents=True)
        self.project_output.write_bytes(b"tiny project compiler output\x00")
        git(self.source, "init", "-q")
        commit(self.source)
        self.target = self.root / "consumer"
        git(self.source, "worktree", "add", "-qb", "consumer", str(self.target))
        self.identity_patch = patch.object(provision.ci, "identity", side_effect=self.identity)
        self.identity_patch.start()
        self.addCleanup(self.identity_patch.stop)
        self.pinned = {p: sha(p) for p in (SCRIPT.with_name("ci.py"), SCRIPT.with_name("lean_gate.py"))}
        self.addCleanup(self.assert_pinned_unchanged)

    def identity(self, repo):
        return {"schema": "fixture", "compiler": "fixture", "platform": "fixture",
                "configuration": {name: sha(repo / name) for name in
                                  ("lean-toolchain", "lakefile.toml", "lake-manifest.json")}}

    def assert_pinned_unchanged(self):
        self.assertEqual({p: sha(p) for p in self.pinned}, self.pinned)

    def assert_unpublished(self):
        self.assertFalse((self.target / ".lake").exists())
        self.assertFalse((self.target / ".lake").is_symlink())
        self.assert_stage_clean()

    def assert_stage_clean(self):
        self.assertEqual(list(self.target.glob(".lake-provision-*")), [])
        self.assertEqual(list((self.target / ".lean-ci").glob("provision-stage-*")), [])

    def source_bytes(self):
        return {str(p.relative_to(self.source)): sha(p) for p in self.source.rglob("*")
                if p.is_file() and ".git" not in p.relative_to(self.source).parts}

    def test_default_is_read_only_plan_with_no_proof_acceptance(self):
        before = self.source_bytes()
        report = provision.seed(self.source, self.target)
        self.assertEqual(report["status"], "plan")
        self.assertEqual(report["selected"], ["packages/TinyDep"])
        self.assertIn("fresh owned checks", report["acceptance"])
        self.assertFalse(report["project_build_included"])
        self.assertFalse(report["producer_idle_acknowledged"])
        self.assertEqual(self.source_bytes(), before)
        self.assert_unpublished()
        self.assertFalse((self.target / ".lean-ci").exists())

    def test_configuration_mismatch_is_refused(self):
        (self.target / "lakefile.toml").write_text('name = "different"\n')
        with self.assertRaisesRegex(ValueError, "identity differs"):
            provision.seed(self.source, self.target, apply=True, producer_idle=True)
        self.assert_unpublished()

    def test_tracked_project_source_mismatch_refused_only_for_project_seed(self):
        (self.target / "JainFirst/Base.lean").write_text("def fixtureValue : Nat := 8\n")
        with self.assertRaisesRegex(ValueError, "Project sources differ"):
            provision.seed(self.source, self.target, include_project=True)
        self.assertEqual(provision.seed(self.source, self.target)["selected"], ["packages/TinyDep"])
        self.assert_unpublished()

    def test_untracked_project_source_is_included_in_compatibility(self):
        extra = self.source / "JainFirst/Untracked.lean"
        extra.write_text("def untrackedProofInput : Nat := 9\n")
        with self.assertRaisesRegex(ValueError, "including untracked Lean files"):
            provision.seed(self.source, self.target, include_project=True)
        (self.target / "JainFirst/Untracked.lean").write_text(extra.read_text())
        report = provision.seed(self.source, self.target, include_project=True)
        self.assertIn("JainFirst/Untracked.lean", report["project_source_sha256"])
        self.assert_unpublished()

    def test_existing_destination_is_never_overwritten(self):
        destination = self.target / ".lake"
        destination.mkdir()
        retained = destination / "research.txt"
        retained.write_text("preserve existing consumer files\n")
        with self.assertRaisesRegex(ValueError, "already exists"):
            provision.seed(self.source, self.target, apply=True, producer_idle=True)
        self.assertEqual(retained.read_text(), "preserve existing consumer files\n")
        self.assertEqual(list(self.target.glob(".lake-provision-*")), [])

    def test_dangling_destination_symlink_is_refused(self):
        destination = self.target / ".lake"
        destination.symlink_to(self.root / "missing", target_is_directory=True)
        with self.assertRaisesRegex(ValueError, "already exists"):
            provision.seed(self.source, self.target, apply=True, producer_idle=True)
        self.assertTrue(destination.is_symlink())
        self.assertEqual(os.readlink(destination), str(self.root / "missing"))

    def test_dirty_and_untracked_package_sources_are_refused(self):
        source = self.package / "Dep.lean"
        original = source.read_text()
        source.write_text("def dependencyValue : Nat := 2\n")
        with self.assertRaisesRegex(ValueError, "modified or untracked sources"):
            provision.seed(self.source, self.target)
        source.write_text(original)
        (self.package / "Untracked.lean").write_text("def extraDependency : Nat := 3\n")
        with self.assertRaisesRegex(ValueError, "modified or untracked sources"):
            provision.seed(self.source, self.target)
        self.assert_unpublished()

    def test_untracked_finder_metadata_is_not_a_source_change(self):
        (self.package / ".DS_Store").write_bytes(b"Finder metadata")
        (self.package / "nested").mkdir()
        (self.package / "nested/.DS_Store").write_bytes(b"more Finder metadata")
        report = provision.seed(self.source, self.target)
        self.assertEqual(report["status"], "plan")
        self.assert_unpublished()

    def test_package_revision_must_match_lock(self):
        manifest = {**self.manifest, "packages": [{**self.manifest["packages"][0], "rev": "f" * 40}]}
        for checkout in (self.source, self.target):
            (checkout / "lake-manifest.json").write_text(json.dumps(manifest))
        with self.assertRaisesRegex(ValueError, "revision differs from lock"):
            provision.seed(self.source, self.target)
        self.assert_unpublished()

    def test_ignored_lean_package_source_is_refused(self):
        (self.package / ".git/info/exclude").write_text("Hidden.lean\n")
        (self.package / "Hidden.lean").write_text("def hiddenDependency : Nat := 5\n")
        self.assertEqual(git(self.package, "status", "--porcelain"), "")
        with self.assertRaisesRegex(ValueError, "ignored Lean sources"):
            provision.seed(self.source, self.target)
        self.assert_unpublished()

    def test_linked_package_git_metadata_is_refused(self):
        external = self.root / "external-dependency"
        self.package.rename(external)
        git(external, "worktree", "add", "-qb", "linked-package", str(self.package))
        with self.assertRaisesRegex(ValueError, "Git metadata must be self-contained"):
            provision.seed(self.source, self.target)
        self.assert_unpublished()

    def test_external_package_object_storage_is_refused(self):
        (self.package / ".git/objects/info/alternates").write_text(str(self.root / "external-objects") + "\n")
        with self.assertRaisesRegex(ValueError, "external Git object storage"):
            provision.seed(self.source, self.target)
        self.assert_unpublished()

    def test_symlink_in_ignored_package_build_is_refused(self):
        outside = self.root / "outside.txt"
        outside.write_text("must not be followed\n")
        (self.package_output.parent / "linked-output").symlink_to(outside)
        with self.assertRaisesRegex(ValueError, "symlink"):
            provision.seed(self.source, self.target, apply=True, producer_idle=True)
        self.assertEqual(outside.read_text(), "must not be followed\n")
        self.assert_unpublished()

    @unittest.skipUnless(platform.system() == "Darwin", "Real APFS clonefile requires macOS")
    def test_internal_relative_file_link_remains_inside_independent_package(self):
        link = self.package / "fixtures/linked-input.lean"
        link.parent.mkdir()
        link.symlink_to("../Dep.lean")
        git(self.package, "add", "fixtures")
        git(self.package, "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
            "commit", "-qm", "internal fixture link")
        self.manifest["packages"][0]["rev"] = git(self.package, "rev-parse", "HEAD")
        for checkout in (self.source, self.target):
            (checkout / "lake-manifest.json").write_text(json.dumps(self.manifest))
        provision.seed(self.source, self.target, apply=True, producer_idle=True)
        copied = self.target / link.relative_to(self.source)
        self.assertTrue(copied.is_symlink())
        self.assertEqual(os.readlink(copied), "../Dep.lean")
        self.assertTrue(copied.resolve().is_relative_to(self.target))
        copied.write_text("changed only in consumer through its internal link")
        self.assertNotEqual(copied.read_text(), link.read_text())
        self.assert_stage_clean()

    def test_apply_requires_producer_idle_acknowledgment(self):
        with contextlib.redirect_stderr(io.StringIO()) as errors, \
                patch.object(provision, "clone_tree") as clone:
            code = provision.main(["--source", str(self.source), "--repo", str(self.target), "--apply"])
        self.assertEqual(code, 1)
        self.assertIn("--producer-idle", errors.getvalue())
        clone.assert_not_called()
        self.assert_unpublished()

    def test_failed_clone_never_falls_back_to_copy_and_cleans_stage(self):
        before = self.source_bytes()
        clone = Mock()
        def unsupported(*args):
            ctypes.set_errno(errno.EXDEV)
            return -1
        clone.side_effect = unsupported
        library = Mock(clonefile=clone)
        with patch.object(provision.platform, "system", return_value="Darwin"), \
                patch.object(provision, "darwin_library", return_value=library), \
                patch.object(provision.shutil, "copyfile", side_effect=AssertionError("ordinary copy")), \
                patch.object(provision.shutil, "copy2", side_effect=AssertionError("ordinary copy")):
            with self.assertRaisesRegex(OSError, "ordinary byte-copy fallback is disabled"):
                provision.seed(self.source, self.target, include_project=True, apply=True, producer_idle=True)
        clone.assert_called_once()
        self.assertEqual(self.source_bytes(), before)
        self.assert_unpublished()

    @unittest.skipUnless(platform.system() == "Darwin", "Real APFS clonefile requires macOS")
    def test_real_cow_seed_has_independent_inodes_and_preserves_sources(self):
        before = self.source_bytes()
        report = provision.seed(self.source, self.target, include_project=True, apply=True, producer_idle=True)
        self.assertEqual(report["status"], "seeded")
        self.assertEqual(report["qualification"], "UNQUALIFIED-DIAGNOSTIC-SEED")
        self.assertTrue(Path(report["receipt"]).is_file())
        self.assertGreater(report["cloned_files"], 0)
        for original in (self.project_output, self.package_output, self.package / "Dep.lean"):
            copied = self.target / original.relative_to(self.source)
            self.assertEqual(copied.read_bytes(), original.read_bytes())
            self.assertEqual(copied.stat().st_dev, original.stat().st_dev)
            self.assertNotEqual(copied.stat().st_ino, original.stat().st_ino)
            copied.write_bytes(b"changed only in the consumer\n")
            self.assertNotEqual(copied.read_bytes(), original.read_bytes())
        self.assertEqual(self.source_bytes(), before)
        self.assert_stage_clean()
        for name in ("tools/lean/ci.py", "tools/lean/lean_gate.py", "JainFirst/Base.lean"):
            self.assertEqual((self.source / name).read_bytes(), (self.target / name).read_bytes())

    @unittest.skipUnless(platform.system() == "Darwin", "Real APFS clonefile requires macOS")
    def test_producer_output_change_during_clone_rejects_and_cleans_stage(self):
        original_clone = provision.clone_file
        def racing_clone(source, target):
            original_clone(source, target)
            if source == self.project_output:
                source.write_bytes(b"producer wrote while clone was running\n")
        with patch.object(provision, "clone_file", side_effect=racing_clone):
            with self.assertRaisesRegex(ValueError, "Producer changed while cloning"):
                provision.seed(self.source, self.target, include_project=True, apply=True, producer_idle=True)
        self.assert_unpublished()

    @unittest.skipUnless(platform.system() == "Darwin", "Real APFS clonefile requires macOS")
    def test_producer_configuration_change_after_clone_rejects_and_cleans_stage(self):
        original_clone = provision.clone_tree
        def racing_tree(source, target, snapshot):
            count = original_clone(source, target, snapshot)
            (self.source / "lakefile.toml").write_text('name = "changed-during-clone"\n')
            return count
        with patch.object(provision, "clone_tree", side_effect=racing_tree):
            with self.assertRaisesRegex(ValueError, "configuration changed during provisioning"):
                provision.seed(self.source, self.target, apply=True, producer_idle=True)
        self.assert_unpublished()

    @unittest.skipUnless(platform.system() == "Darwin", "Real exclusive publication requires macOS")
    def test_competing_empty_destination_is_not_replaced_at_publication(self):
        original_publish = provision.publish
        competing_inode = []
        def racing_publish(stage, destination):
            destination.mkdir()
            competing_inode.append(destination.stat().st_ino)
            original_publish(stage, destination)
        with patch.object(provision, "publish", side_effect=racing_publish):
            with self.assertRaisesRegex(OSError, "exclusive publication failed"):
                provision.seed(self.source, self.target, apply=True, producer_idle=True)
        destination = self.target / ".lake"
        self.assertEqual(destination.stat().st_ino, competing_inode[0])
        self.assertEqual(list(destination.iterdir()), [])
        self.assert_stage_clean()


if __name__ == "__main__":
    unittest.main()
