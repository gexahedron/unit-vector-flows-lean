"""Exercise the Comparator driver without a project build or a kernel substitute."""

import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import tempfile
import unittest
from unittest.mock import patch

from comparator import run


class RunnerTest(unittest.TestCase):
    def setUp(self):
        temp = tempfile.TemporaryDirectory()
        self.addCleanup(temp.cleanup)
        self.root = Path(temp.name)
        (self.root / "JainFirst").mkdir()
        (self.root / "comparator").mkdir()
        self.path = self.root / "JainFirst/ComparatorChallenge.lean"
        for name in (*run.SETTINGS, "comparator/Challenge.lean"):
            shutil.copyfile(run.ROOT / name, self.root / name)
        self.enter_patch = patch.object(run, "ROOT", self.root)
        self.enter_patch.start()
        self.addCleanup(self.enter_patch.stop)

    def test_policy_rejects_an_extra_axiom(self):
        run.check_policy()
        file = self.root / "comparator.json"
        config = json.loads(file.read_text())
        config["permitted_axioms"].append("sorryAx")
        file.write_text(json.dumps(config))
        with self.assertRaises(ValueError):
            run.check_policy()

    def test_staged_file_removed_on_failure(self):
        with self.assertRaisesRegex(RuntimeError, "test failure"):
            with run.stage(run.CHALLENGE, "Challenge.lean"):
                self.assertTrue(self.path.is_file())
                raise RuntimeError("test failure")
        self.assertFalse(self.path.exists())

    def test_never_overwrite_an_existing_file_or_link(self):
        self.path.write_text("existing")
        with self.assertRaises(FileExistsError), run.stage(run.CHALLENGE, "Challenge.lean"):
            self.fail()
        self.assertEqual(self.path.read_text(), "existing")
        self.path.unlink()
        self.path.symlink_to(self.root / "missing")
        with self.assertRaises(FileExistsError), run.stage(run.CHALLENGE, "Challenge.lean"):
            self.fail()
        self.assertFalse(self.path.exists())
        self.assertTrue(self.path.is_symlink())

    def test_external_edits_are_preserved(self):
        with self.assertRaisesRegex(RuntimeError, "changed externally"):
            with run.stage(run.CHALLENGE, "Challenge.lean"):
                self.path.write_text("edit")
        self.assertEqual(self.path.read_text(), "edit")

    def test_both_checksum_lists_and_trusted_settings(self):
        bundle = self.root / "bundle"
        bundle.mkdir()
        for name in run.SETTINGS:
            shutil.copyfile(self.root / name, bundle / name)
        lines = []
        for stem in run.MODULES:
            value = stem.encode()
            (bundle / (stem + ".ndjson.gz")).write_bytes(gzip.compress(value))
            lines.append(f"{hashlib.sha256(value).hexdigest()}  {stem}.ndjson\n")
        (bundle / "transferred.sha256").write_text(run.transport_hashes(bundle))
        (bundle / "exported.sha256").write_text("".join(lines))
        run.unpack(bundle, self.root)
        self.assertEqual((self.root / "solution.ndjson").read_bytes(), b"solution")
        (bundle / "exported.sha256").write_text("")
        with tempfile.TemporaryDirectory() as work, self.assertRaisesRegex(ValueError, "Unpacked"):
            run.unpack(bundle, Path(work))
        (bundle / "solution.ndjson.gz").write_bytes(b"corrupt")
        with self.assertRaisesRegex(ValueError, "Compressed"):
            run.unpack(bundle, self.root)
        (bundle / "comparator.json").write_text("{}")
        with self.assertRaisesRegex(ValueError, "comparator.json"):
            run.unpack(bundle, self.root)

    def test_only_the_expected_control_rejection_allows_replay(self):
        for code, output in [(0, "accepted"), (2, "missing bwrap"), (1, "wrong statement")]:
            result = subprocess.CompletedProcess([], code, output)
            with self.subTest(code=code), patch.object(run, "unpack"), \
                    patch.object(subprocess, "run", return_value=result) as invoke:
                with self.assertRaisesRegex(ValueError, "Expected rejection"):
                    run.replay(self.root, [])
                self.assertEqual(invoke.call_count, 1)


if __name__ == "__main__":
    unittest.main()
