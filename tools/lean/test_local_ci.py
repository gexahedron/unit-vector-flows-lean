"""Local cache selection and real cross-worktree isolation checks."""
import contextlib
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
import tempfile
import time
import unittest
from unittest.mock import patch


SCRIPT = Path(__file__).with_name("local_ci.py").resolve()
spec = importlib.util.spec_from_file_location("local_lean_ci", SCRIPT)
local_ci = importlib.util.module_from_spec(spec)
spec.loader.exec_module(local_ci)


def git(repo, *args):
    return subprocess.check_output(
        ["git", "-c", "core.hooksPath=/dev/null", "-C", str(repo), *args],
        text=True, stderr=subprocess.STDOUT,
    ).strip()


def commit(repo):
    git(repo, "add", ".")
    git(repo, "-c", "user.name=Test", "-c", "user.email=test@example.invalid",
        "commit", "-qm", "test fixture")


class CacheSelection(unittest.TestCase):
    def setUp(self):
        self.temporary = tempfile.TemporaryDirectory()
        self.addCleanup(self.temporary.cleanup)
        self.root = Path(self.temporary.name).resolve()
        self.repo = self.root / "main"
        self.repo.mkdir()
        git(self.repo, "init", "-q")
        (self.repo / "README").write_text("fixture\n")
        commit(self.repo)

    def test_linked_checkouts_share_default_but_not_state(self):
        first, second = self.root / "first", self.root / "second"
        git(self.repo, "worktree", "add", "-qb", "first", str(first))
        git(self.repo, "worktree", "add", "-qb", "second", str(second))
        expected = self.repo / ".git/jain-lean-cache"
        for checkout in (self.repo, first, second):
            self.assertEqual(local_ci.select_cache(checkout, environment={}), expected)
        self.assertNotEqual(first / ".lean-ci", second / ".lean-ci")
        self.assertFalse(expected.exists(), "Selecting a cache must not create it")

    def test_explicit_cache_overrides_environment_and_git_default(self):
        configured, explicit = self.root / "configured", self.root / "explicit"
        environment = {"JAIN_LEAN_CACHE": str(configured)}
        self.assertEqual(local_ci.select_cache(self.repo, environment=environment), configured)
        self.assertEqual(local_ci.select_cache(self.repo, explicit, environment), explicit)
        self.assertEqual(environment["JAIN_LEAN_CACHE"], str(configured))

    def test_non_git_fallback_and_empty_environment(self):
        other = self.root / "source-archive"
        other.mkdir()
        self.assertEqual(local_ci.select_cache(other, environment={}), other / ".lean-ci/cache")
        self.assertEqual(local_ci.select_cache(other, environment={"JAIN_LEAN_CACHE": ""}),
                         other / ".lean-ci/cache")

    def test_forwards_state_and_subcommand_options_using_process_replacement(self):
        cache = self.root / "shared"
        forwarded = ["--state", "private-state", "build", "--plan", "plan.json",
                     "--fresh", "--jobs", "2", "--memory-mib", "2048"]
        with patch.object(local_ci, "select_cache", return_value=cache), \
                patch.object(local_ci.os, "execv") as execute, \
                contextlib.redirect_stderr(io.StringIO()) as diagnostic:
            result = local_ci.main(["--repo", str(self.repo), *forwarded])
        self.assertIsNone(result)
        self.assertEqual(execute.call_args.args, (sys.executable, [
            sys.executable, str(SCRIPT.with_name("ci.py")),
            "--repo", str(self.repo), "--cache-dir", str(cache), *forwarded,
        ]))
        self.assertIn(str(cache), diagnostic.getvalue())

    def test_help_remains_owned_by_ci(self):
        with patch.object(local_ci, "select_cache", return_value=self.root / "cache"), \
                patch.object(local_ci.os, "execv") as execute, \
                contextlib.redirect_stderr(io.StringIO()):
            local_ci.main(["--repo", str(self.repo), "--help"])
        self.assertEqual(execute.call_args.args[1][-1], "--help")

    @unittest.skipUnless(os.name == "posix", "PID-preserving exec and POSIX signals required")
    def test_sigterm_reaches_replaced_driver_and_cleans_its_worker(self):
        launcher = self.root / "launcher"
        launcher.mkdir()
        wrapper = launcher / "local_ci.py"
        shutil.copyfile(SCRIPT, wrapper)
        ready, cleaned = self.root / "ready.json", self.root / "cleaned.json"
        # A tiny stand-in for ci.py owns a compiler child and cleans it on TERM.
        # The wrapper must preserve that driver's PID and cancellation behavior.
        (launcher / "ci.py").write_text(
            "import json, os, signal, subprocess, sys, time\n"
            "from pathlib import Path\n"
            "worker = subprocess.Popen([sys.executable, '-c', 'import time; time.sleep(120)'])\n"
            "def stop(signum, frame):\n"
            "    worker.terminate()\n"
            "    worker.wait(timeout=5)\n"
            "    Path(os.environ['JAIN_TEST_CLEANED']).write_text(json.dumps({\n"
            "        'pid': os.getpid(), 'worker': worker.pid, 'worker_exit': worker.returncode}))\n"
            "    raise SystemExit(128 + signum)\n"
            "signal.signal(signal.SIGTERM, stop)\n"
            "ready = Path(os.environ['JAIN_TEST_READY'])\n"
            "pending = ready.with_suffix('.tmp')\n"
            "pending.write_text(json.dumps({'pid': os.getpid(), 'worker': worker.pid}))\n"
            "pending.replace(ready)\n"
            "while True: time.sleep(1)\n"
        )
        environment = dict(os.environ, JAIN_TEST_READY=str(ready), JAIN_TEST_CLEANED=str(cleaned))
        process = subprocess.Popen(
            [sys.executable, str(wrapper), "--repo", str(self.repo),
             "--cache-dir", str(self.root / "cache"), "build", "--plan", "unused.json"],
            env=environment, stdout=subprocess.DEVNULL, stderr=subprocess.PIPE,
            text=True, start_new_session=True,
        )
        try:
            deadline = time.monotonic() + 10
            while not ready.exists() and process.poll() is None and time.monotonic() < deadline:
                time.sleep(0.02)
            self.assertTrue(ready.exists(), "Driver failed to start before cancellation")
            started = json.loads(ready.read_text())
            self.assertEqual(started["pid"], process.pid, "Wrapper must exec the driver in place")
            process.send_signal(signal.SIGTERM)
            _, errors = process.communicate(timeout=10)
            self.assertEqual(process.returncode, 128 + signal.SIGTERM, errors)
            self.assertTrue(cleaned.exists(), "TERM must run the driver's cleanup handler")
            result = json.loads(cleaned.read_text())
            self.assertEqual(result["pid"], process.pid)
            self.assertEqual(result["worker"], started["worker"])
            self.assertEqual(result["worker_exit"], -signal.SIGTERM)
            with self.assertRaises(ProcessLookupError):
                os.kill(result["worker"], 0)
        finally:
            # Also clean the isolated process group if any assertion fails before
            # the stand-in driver's normal worker cleanup finishes.
            with contextlib.suppress(ProcessLookupError):
                os.killpg(process.pid, signal.SIGKILL)
            process.communicate(timeout=10)


@unittest.skipUnless(shutil.which("lake") and shutil.which("lean"), "Lake/Lean not installed")
class RealSharedCache(unittest.TestCase):
    def test_two_worktrees_share_warm_outputs_and_isolate_fresh_changes(self):
        with tempfile.TemporaryDirectory() as directory:
            root = Path(directory).resolve()
            repo = root / "source"
            (repo / "JainFirst").mkdir(parents=True)
            (repo / "lean-toolchain").write_text(
                (SCRIPT.parents[2] / "lean-toolchain").read_text())
            (repo / "lakefile.toml").write_text(
                'name = "local_cache_test"\n[[lean_lib]]\nname = "JainFirst"\n')
            (repo / ".gitignore").write_text(".lake/\n.lean-ci/\n")
            (repo / "JainFirst/Shared.lean").write_text(
                "module\nnamespace JainFirst\n"
                "@[expose] public def sharedOffset : Nat := 0\nend JainFirst\n")
            (repo / "JainFirst/Base.lean").write_text(
                "module\npublic import JainFirst.Shared\nnamespace JainFirst\n"
                "@[expose] public def value : Nat := 7 + sharedOffset\nend JainFirst\n")
            (repo / "JainFirst/Result.lean").write_text(
                "module\npublic import JainFirst.Base\nnamespace JainFirst\n"
                "public theorem value_positive : 0 < value := by decide\nend JainFirst\n")
            (repo / "JainFirst/Audit.lean").write_text(
                "module\npublic import JainFirst.Result\n#print axioms JainFirst.value_positive\n")
            (repo / "JainFirst.lean").write_text("import JainFirst.Audit\n")
            (repo / "contribution.json").write_text(json.dumps({
                "action": "shared-cache-isolation", "roots": ["JainFirst.Base", "JainFirst.Result"],
                "audits": ["JainFirst.Audit"],
            }))
            git(repo, "init", "-q")
            subprocess.run(["lake", "--keep-toolchain", "env", "true"], cwd=repo,
                           check=True, stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
            commit(repo)
            first, second = root / "first", root / "second"
            git(repo, "worktree", "add", "-qb", "first", str(first))
            git(repo, "worktree", "add", "-qb", "second", str(second))
            environment = os.environ.copy()
            environment.pop("JAIN_LEAN_CACHE", None)

            def command(checkout, *arguments):
                process = subprocess.run(
                    [sys.executable, str(SCRIPT), "--repo", str(checkout), *arguments],
                    cwd=checkout, env=environment, text=True, stdout=subprocess.PIPE,
                    stderr=subprocess.STDOUT, timeout=180,
                )
                self.assertEqual(process.returncode, 0, process.stdout)
                return process.stdout

            def replan(checkout):
                command(checkout, "plan", "--contribution", str(checkout / "contribution.json"))

            def build(checkout, *arguments):
                return command(checkout, "build", "--plan", str(checkout / ".lean-ci/plan.json"),
                               *arguments)

            replan(first)
            cold = build(first)
            self.assertIn("Built JainFirst.Base", cold)
            self.assertFalse((second / ".lake/build").exists())
            replan(second)
            warm = build(second)
            self.assertNotIn("Built JainFirst.Base", warm)
            self.assertNotIn("Built JainFirst.Shared", warm)
            output = Path(".lake/build/lib/lean/JainFirst/Base.olean")
            first_output, second_output = first / output, second / output
            original_hash = hashlib.sha256(first_output.read_bytes()).hexdigest()
            self.assertEqual(first_output.stat().st_dev, second_output.stat().st_dev)
            self.assertEqual(first_output.stat().st_ino, second_output.stat().st_ino,
                             "Same-volume warm artifacts should be hardlinked by Lake")

            source = second / "JainFirst/Base.lean"
            source.write_text(source.read_text().replace(":= 7", ":= 8"))
            replan(second)
            fresh = build(second, "--fresh")
            self.assertIn("Built JainFirst.Base", fresh)
            self.assertIn("Built JainFirst.Result", fresh)
            self.assertEqual(hashlib.sha256(first_output.read_bytes()).hexdigest(), original_hash)
            self.assertNotEqual(hashlib.sha256(second_output.read_bytes()).hexdigest(), original_hash)
            self.assertNotEqual(first_output.stat().st_ino, second_output.stat().st_ino)
            self.assertEqual((first / "JainFirst/Base.lean").read_text().count(":= 7"), 1)

            latest = json.loads((second / ".lean-ci/latest.json").read_text())
            run = Path(latest["run"])
            self.assertEqual(latest["status"], "strict-roots-passed-review-required")
            records = json.loads((run / "strict-results.json").read_text())["records"]
            self.assertEqual({r["module"] for r in records},
                             {"JainFirst.Base", "JainFirst.Result", "JainFirst.Audit"})
            self.assertTrue(all(r["status"] == "passed" and r["inputs_stable"] for r in records))
            self.assertTrue(all("-DwarningAsError=true" in r["command"] for r in records))
            inherited = json.loads((run / "strict-inherited.json").read_text())
            self.assertTrue(inherited["inputs_stable"])
            self.assertTrue(any(p.endswith("JainFirst/Shared.olean") for p in inherited["borrowed"]))
            self.assertTrue(all(not Path(p).exists() for p in inherited["borrowed"]))
            self.assertTrue((first / ".lean-ci/latest.json").is_file())
            self.assertNotEqual(Path(json.loads((first / ".lean-ci/latest.json").read_text())["run"]), run)


if __name__ == "__main__":
    unittest.main()
