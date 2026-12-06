#!/usr/bin/env python3
"""Fetch pinned external proof artifacts on an owned GitHub Actions runner.

Only the pinned Mathlib cache executable, its tooling prerequisites, and Lake
package configurations may be bootstrapped from source.
Tau Ceti is fetched at its exact revision, then requested with --no-build.
Missing cache parts are a hard failure; there is no source-build fallback.
"""

import hashlib
import json
import os
from pathlib import Path
import signal
import subprocess
import sys
import time


PINS = {
    "TauCeti": ("TauCetiProject/TauCeti", "aa3cfad1274c06cff25f2b58848498b3c3f68d0f"),
    "mathlib": ("leanprover-community/mathlib4", "fc4f59e577feb1a4956671bc04ac18aaaf8cd842"),
    "plausible": ("leanprover-community/plausible", "054b228ce0ac61d767c6e71ba73a24728f191b72"),
    "LeanSearchClient": ("leanprover-community/LeanSearchClient", "4fb58e749ef3fc0395fe274f6cab70c2ea85f1c9"),
    "importGraph": ("leanprover-community/import-graph", "8370c640afcd1cc3fb1cb9bf1560cc66eafee5e0"),
    "proofwidgets": ("leanprover-community/ProofWidgets4", "2f0f3520daeac2d9310ff25b7a877a0e5cdaa203"),
    "aesop": ("leanprover-community/aesop", "66ff77cf0c4c898799e4b94d14db55f7a02d0c5a"),
    "Qq": ("leanprover-community/quote4", "ff055a2fcc835935e0ae607339b455a5f5896b4b"),
    "batteries": ("leanprover-community/batteries", "b4b25a3886a16daacaf6615c2eea7170a6e8f458"),
    "Cli": ("leanprover/lean4-cli", "50810f72af7618bee62fe9800dc26e806c188703"),
}
TARGETS = {
    "JainFirst.Pairwise.NativeOrdinary" + suffix for suffix in (
        "BrokenBoundaryAudit", "BrokenBoundaryFaces", "BrokenBoundaryWeights",
        "CorrectionFamily", "CorrectionFamilyAllStageCounts", "CorrectionFamilyCounts",
        "CurvedAlgebra", "CurvedAudit", "CurvedBoundary", "CurvedConvention",
        "CurvedEndpoint", "CurvedPackage", "CurvedParity", "DiscBoundaryAudit",
        "DiscBoundaryCore", "DiscBoundaryFaces", "DiscBoundaryGraph",
        "DiscBoundaryMonomials", "DiscBoundaryTrine",
        "BrokenBoundaryAllStageWeights", "BrokenBoundaryLocalWeights", "CurvedLocalBoundary",
        "CurvedLocalEndpoint", "CurvedExtensionsAudit",
    )
}
TOOLCHAIN = "leanprover/lean4:v4.36.0"
CONFIG_NAMES = ("lean-toolchain", "lake-manifest.json", "lakefile.toml", "lakefile.lean")
PARTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ilean", ".ir.sig")


class BootstrapError(Exception):
    pass


def require(ok, message):
    if not ok:
        raise BootstrapError(message)


def sha(path):
    before = path.stat()
    result = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            result.update(block)
    after = path.stat()
    signature = lambda s: (s.st_dev, s.st_ino, s.st_size, s.st_mtime_ns, s.st_ctime_ns)
    require(signature(before) == signature(after), f"Changed while hashing: {path}")
    return result.hexdigest()


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")


class Bootstrap:
    def __init__(self):
        require(os.environ.get("GITHUB_ACTIONS") == "true",
                "Run only in the dedicated, owned GitHub Actions job; local execution is disabled")
        require(os.environ.get("ORDINARY_CI_BASE") and os.environ.get("ORDINARY_CI_TOOLCHAIN"),
                "ORDINARY_CI_BASE and ORDINARY_CI_TOOLCHAIN must be explicitly set")
        self.base = Path(os.environ["ORDINARY_CI_BASE"]).absolute()
        self.repo = self.base / "unit-vector-flows-lean"
        self.build = self.base / "build"
        self.toolchain = Path(os.environ["ORDINARY_CI_TOOLCHAIN"]).absolute()
        self.lake = self.toolchain / "bin/lake"
        self.packages = self.repo / ".lake/packages"
        self.record_dir = self.build / "ci-bootstrap"
        require(not self.repo.is_symlink() and self.repo.is_dir(),
                "Expected a real repository worktree at ORDINARY_CI_BASE/unit-vector-flows-lean")
        require(Path(os.environ.get("ORDINARY_CI_SHARED_REPO", str(self.repo))).absolute() == self.repo,
                "This bootstrap requires the root worktree to own its package checkouts")
        require(self.lake.is_file() and (self.toolchain / "bin/lean").is_file(),
                "The pinned toolchain must be installed before bootstrap")
        self.record_dir.mkdir(parents=True, exist_ok=True)
        self.logs = self.record_dir / "logs"
        self.logs.mkdir(exist_ok=True)
        require(not (self.record_dir / "provenance.json").exists(),
                "Refusing to overwrite an earlier bootstrap run; use a fresh CI job")
        self.env = os.environ.copy()
        # Ignore ambient path/cache overrides; every child uses this job's roots.
        for key in list(self.env):
            if key.startswith(("MATHLIB_CACHE_", "LAKE_CACHE_")) or key in {
                "LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_CONFIG",
                "LAKE_ARTIFACT_CACHE", "LAKE_RESTORE_ARTIFACTS",
            }:
                self.env.pop(key)
        self.env.update({
            "PATH": str(self.toolchain / "bin") + os.pathsep + self.env.get("PATH", ""),
            "GIT_TERMINAL_PROMPT": "0", "MATHLIB_NO_CACHE_ON_UPDATE": "1",
            "MATHLIB_CACHE_DIR": str(self.build / "mathlib-cache"),
            "MATHLIB_CACHE_PARALLEL_MAX": "8", "LAKE_CACHE_DIR": str(self.build / "lake-cache"),
            "LAKE_RESTORE_ARTIFACTS": "true", "LEAN_NUM_THREADS": "3",
            "ORDINARY_CI_SHARED_REPO": str(self.repo), "ORDINARY_CI_DISABLE_PEER_REUSE": "1",
        })
        self.commands = []
        self.record = {
            "schema": "gexahedron.ordinary-ci-external-bootstrap/v1", "status": "running",
            "helper_sha256": sha(Path(__file__)), "commands": self.commands,
            "ci": {key: os.environ.get(key) for key in (
                "GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_WORKFLOW_REF",
                "GITHUB_WORKFLOW_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_JOB",
            )},
            "external_proof_build_fallback": False,
            "allowed_bootstrap": "Pinned Mathlib cache executable, its tooling prerequisites, and Lake package configurations only",
            "trust_scope": "Official pinned caches; artifact presence and SHA256 inventory do not independently replay inherited proof kernels",
        }
        self.nodes = {}
        self.source_snapshot = {}

    def save(self):
        write_json(self.record_dir / "provenance.json", self.record)

    def run(self, name, args, cwd=None, timeout=600, required=True, env=None):
        log = self.logs / f"{len(self.commands):02d}-{name}.log"
        argv = [str(arg) for arg in args]
        command = {"name": name, "argv": argv, "cwd": str(cwd or self.repo),
                   "timeout_seconds": timeout, "log": str(log.relative_to(self.record_dir))}
        self.commands.append(command)
        self.save()
        print(f"[bootstrap] {name}", flush=True)
        start = time.monotonic()
        with log.open("wb") as output:
            process = subprocess.Popen(argv, cwd=cwd or self.repo, env=env or self.env,
                                       stdout=output, stderr=subprocess.STDOUT, start_new_session=True)
            try:
                code = process.wait(timeout=timeout)
            except BaseException:
                try:
                    os.killpg(process.pid, signal.SIGTERM)
                except ProcessLookupError:
                    pass
                try:
                    process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    try:
                        os.killpg(process.pid, signal.SIGKILL)
                    except ProcessLookupError:
                        pass
                    process.wait()
                command.update(exit_code=process.returncode, interrupted_or_timed_out=True,
                               seconds=round(time.monotonic() - start, 2))
                self.save()
                raise
        command.update(exit_code=code, seconds=round(time.monotonic() - start, 2), log_sha256=sha(log))
        self.save()
        require(not required or code == 0, f"{name} failed with exit {code}; see {log}")
        return code, log.read_text(errors="replace")

    def git_identity(self, root, expected=None):
        _, text = self.run("git-identity-" + root.name,
                           ["git", "-C", root, "rev-parse", "--show-toplevel", "HEAD", "HEAD^{tree}"],
                           timeout=60)
        lines = text.strip().splitlines()
        require(len(lines) == 3 and Path(lines[0]).resolve() == root.resolve(),
                f"Incorrect git checkout root: {root}")
        require(expected is None or lines[1] == expected, f"Wrong pinned HEAD in {root}")
        self.run("git-clean-" + root.name, ["git", "-C", root, "diff", "--exit-code", "HEAD", "--"],
                 timeout=60)
        return {"head": lines[1], "tree": lines[2]}

    def checkout_packages(self):
        self.record["repository"] = self.git_identity(self.repo)
        require((self.repo / "lean-toolchain").read_text().strip() == TOOLCHAIN,
                "This helper is reviewed only for Lean 4.36.0")
        self.record["compiler"] = {"toolchain": TOOLCHAIN,
            "lean_sha256": sha(self.toolchain / "bin/lean"), "lake_sha256": sha(self.lake)}
        manifest = json.loads((self.repo / "lake-manifest.json").read_text())
        entries = manifest["packages"]
        require(len(entries) == 10 and {entry["name"] for entry in entries} == set(PINS),
                "Root manifest must contain exactly the ten reviewed packages")
        self.record["root_configs"] = {name: sha(self.repo / name) for name in CONFIG_NAMES
                                        if (self.repo / name).is_file()}
        identities = {}
        self.packages.mkdir(parents=True, exist_ok=True)
        for entry in entries:
            name, revision, url = entry["name"], entry["rev"], entry["url"]
            require(entry["type"] == "git" and entry.get("subDir") is None and
                    revision == PINS[name][1] and
                    url.rstrip("/").removesuffix(".git") == "https://github.com/" + PINS[name][0],
                    f"Unreviewed dependency identity: {name}")
            root = self.packages / name
            require(not root.is_symlink(), f"Dependency must be owned by this fresh runner: {root}")
            if not root.exists():
                self.run("init-" + name, ["git", "init", root], timeout=60)
                self.run("remote-" + name, ["git", "-C", root, "remote", "add", "origin", url], timeout=60)
                self.run("fetch-" + name, ["git", "-C", root, "fetch", "--depth=1", "--no-tags", "origin", revision], timeout=600)
                self.run("checkout-" + name, ["git", "-C", root, "checkout", "--detach", revision], timeout=120)
            identities[name] = {"url": url, "revision": revision, **self.git_identity(root, revision)}
        # Lake's TauCeti-root command must use these same exact dependency checkouts.
        shared = self.packages / "TauCeti/.lake/packages"
        shared.parent.mkdir(exist_ok=True)
        if shared.is_symlink():
            require(shared.resolve() == self.packages.resolve(), "Unexpected TauCeti package symlink")
        else:
            require(not shared.exists(), "Refusing to replace TauCeti's existing package directory")
            shared.symlink_to(self.packages, target_is_directory=True)
        for root_name in ("mathlib", "TauCeti"):
            nested = json.loads((self.packages / root_name / "lake-manifest.json").read_text())
            require(all(item["name"] in PINS and item["rev"] == PINS[item["name"]][1]
                        for item in nested["packages"]), f"Conflicting transitive pins in {root_name}")
        self.record["packages"] = identities

    def plan(self):
        target_path = self.build / "new-targets.txt"
        targets = target_path.read_text().split()
        require(len(targets) == 24 and set(targets) == TARGETS, "Unexpected strict target inventory")
        builder = self.build / "lean_build.py"
        self.record["builder_sha256"] = sha(builder)
        self.record["target_inventory_sha256"] = sha(target_path)
        self.record["targets"] = sorted(targets)
        self.run("plan", [sys.executable, builder, "--plan", *targets], timeout=600)
        closure = self.build / "closure.json"
        self.nodes = json.loads(closure.read_text())
        require(set(targets) <= set(self.nodes), "Planning graph omits strict targets")
        allowed_roots = {self.repo, *(self.packages / name for name in PINS)}
        for module, node in self.nodes.items():
            root = Path(node["root"])
            require(root in allowed_roots and Path(node["source"]) ==
                    root.joinpath(*module.split(".")).with_suffix(".lean"),
                    f"Unrecognized planning source/root for {module}")
            expected_output = (self.build / "lib/lean" if root == self.repo else
                               self.build / "packages" / root.name / "lib/lean")
            require(Path(node["output"]) == expected_output.joinpath(*module.split(".")).with_suffix(".olean"),
                    f"Unrecognized private output for {module}")
        (self.build / "current-closure.json").write_bytes(closure.read_bytes())
        sources = {Path(node["source"]) for node in self.nodes.values()}
        for root in allowed_roots:
            sources.update(root / name for name in CONFIG_NAMES if (root / name).is_file())
        sources.update((builder, target_path, closure, self.build / "current-closure.json"))
        self.source_snapshot = {str(path): sha(path) for path in sorted(sources)}
        write_json(self.record_dir / "source-config-before.json", self.source_snapshot)
        self.record["closure_sha256"] = sha(closure)
        self.record["closure_count"] = len(self.nodes)

    def selected(self, tau):
        return {module for module, node in self.nodes.items()
                if Path(node["root"]) != self.repo and
                (Path(node["root"]).name == "TauCeti") == tau}

    def frontier(self, selected):
        imported = {dependency for module in selected for dependency in self.nodes[module]["imports"]
                    if dependency in selected}
        roots = sorted(selected - imported)
        require(not selected or roots, "Unexpected cycle in external planning graph")
        return roots

    def missing(self, selected):
        result = []
        for module in sorted(selected):
            node = self.nodes[module]
            stem = Path(node["root"]) / ".lake/build/lib/lean" / Path(*module.split("."))
            absent = [str(stem) + suffix for suffix in PARTS if not Path(str(stem) + suffix).is_file()]
            if absent:
                result.append({"module": module, "missing_parts": absent})
        return result

    def prune_archives(self, root):
        # The caller has already checked all six parts for the corresponding cache.
        count = size = 0
        retained = {}
        retained_inodes = set()
        retained_allocated_bytes = 0
        if root.is_dir():
            for path in root.rglob("*"):
                if path.is_file() and not path.is_symlink():
                    stat = path.stat()
                    if path.suffix == ".ltar":
                        size += stat.st_size
                        path.unlink()
                        count += 1
                    else:
                        group = retained.setdefault(path.suffix or "<extensionless>",
                                                    {"files": 0, "logical_bytes": 0})
                        group["files"] += 1
                        group["logical_bytes"] += stat.st_size
                        inode = (stat.st_dev, stat.st_ino)
                        if inode not in retained_inodes:
                            retained_inodes.add(inode)
                            retained_allocated_bytes += stat.st_blocks * 512
        self.record.setdefault("compressed_archive_cleanup", []).append(
            {"root": str(root), "ltar_entries_unlinked": count, "logical_bytes_unlinked": size,
             "retained_by_suffix": retained,
             "retained_unique_inode_allocated_bytes": retained_allocated_bytes,
             "scope": "Only literal *.ltar entries are unlinked; unknown extensions and extracted backing outputs remain. Logical bytes unlinked need not equal disk space released when another hardlink remains."})

    def fetch(self):
        mathlib, tau = self.selected(False), self.selected(True)
        require(mathlib and tau, "Expected both Mathlib/dependency and TauCeti prerequisites")
        self.record["external_counts"] = {"mathlib_and_dependencies": len(mathlib), "TauCeti": len(tau)}
        write_json(self.record_dir / "external-targets.json", {
            "mathlib_closure": sorted(mathlib), "mathlib_roots": self.frontier(mathlib),
            "TauCeti_closure": sorted(tau), "TauCeti_roots": self.frontier(tau)})
        # Only this invocation may compile the small, pinned cache tool and its
        # tooling prerequisites. It does not request any Mathlib/TauCeti proof build.
        code, _ = self.run("mathlib-cache", [self.lake, "--no-cache", "exe", "cache", "get",
            "--repo=leanprover-community/mathlib4", "--cache-from=master", *self.frontier(mathlib)],
            timeout=2400, required=False)
        absent = self.missing(mathlib)
        if code or absent:
            write_json(self.record_dir / "missing-external-parts.json", self.missing(mathlib | tau))
            raise BootstrapError(f"Pinned Mathlib cache incomplete (exit {code}; {len(absent)} modules missing parts); no proof compilation fallback")
        self.prune_archives(self.build / "mathlib-cache")
        config = self.record_dir / "lake-config.toml"
        config.write_text('cache.defaultService = "tauceti-public"\n\n[[cache.service]]\n'
                          'name = "tauceti-public"\nkind = "s3"\n'
                          'artifactEndpoint = "https://cache.taucetiproject.org/artifacts"\n'
                          'revisionEndpoint = "https://cache.taucetiproject.org/revisions"\n')
        self.env["LAKE_CONFIG"] = str(config)
        self.record["lake_config_sha256"] = sha(config)
        tau_root = self.packages / "TauCeti"
        # --mappings-only prevents downloading the whole TauCeti library. Explicit
        # --rev forbids Lake's default ancestor search. Its pinned package config
        # platformIndependent=true suppresses the platform path component.
        code, _ = self.run("tauceti-mappings", [self.lake, "cache", "get", "--mappings-only",
            "--service=tauceti-public", "--repo=TauCetiProject/TauCeti",
            "--rev=" + PINS["TauCeti"][1], "--toolchain=" + TOOLCHAIN],
            cwd=tau_root, timeout=600, required=False)
        if code == 0:
            code, _ = self.run("tauceti-cache", [self.lake, "--no-build", "--try-cache", "build",
                *("+" + module + ":olean" for module in self.frontier(tau))],
                cwd=tau_root, timeout=2400, required=False)
        absent = self.missing(mathlib | tau)
        write_json(self.record_dir / "missing-external-parts.json", absent)
        require(code == 0 and not absent,
                f"Pinned external cache incomplete (exit {code}; {len(absent)} modules missing parts); no proof compilation fallback")
        self.prune_archives(self.build / "lake-cache")

    def finish(self):
        after = {path: sha(Path(path)) for path in self.source_snapshot}
        write_json(self.record_dir / "source-config-after.json", after)
        require(after == self.source_snapshot, "Sources/configurations changed during cache bootstrap")
        require(self.record["root_configs"] == {name: sha(self.repo / name) for name in self.record["root_configs"]},
                "Root configuration changed during package checkout")
        for name, (_, revision) in PINS.items():
            require(self.git_identity(self.packages / name, revision) ==
                    {key: self.record["packages"][name][key] for key in ("head", "tree")},
                    f"Dependency identity changed: {name}")
        inventory = {}
        for module in sorted(self.selected(False) | self.selected(True)):
            node = self.nodes[module]
            stem = Path(node["root"]) / ".lake/build/lib/lean" / Path(*module.split("."))
            private_stem = Path(node["output"]).with_suffix("")
            parts = {}
            for suffix in PARTS:
                source, destination = Path(str(stem) + suffix), Path(str(private_stem) + suffix)
                parts[suffix] = {"path": str(source), "bytes": source.stat().st_size, "sha256": sha(source)}
                destination.parent.mkdir(parents=True, exist_ok=True)
                if destination.is_symlink():
                    require(destination.resolve() == source.resolve(), f"Unexpected existing union link: {destination}")
                else:
                    require(not destination.exists(), f"Refusing to replace private union artifact: {destination}")
                    destination.symlink_to(source)
            inventory[module] = {"source_sha256": self.source_snapshot[node["source"]], "artifacts": parts}
        write_json(self.record_dir / "external-artifacts.json", inventory)
        self.record.update(status="ready", all_six_external_parts=True,
                           external_module_count=len(inventory), artifact_part_count=6 * len(inventory),
                           sources_and_configurations_unchanged=True,
                           external_artifact_inventory_sha256=sha(self.record_dir / "external-artifacts.json"))
        self.save()
        print(f"[bootstrap] ready: {len(inventory)} external modules; all six parts; private union symlinks only", flush=True)


def main():
    task = None
    try:
        task = Bootstrap()
        task.checkout_packages()
        task.plan()
        task.fetch()
        task.finish()
        return 0
    except (BootstrapError, OSError, ValueError, KeyError, subprocess.TimeoutExpired) as error:
        if task is not None:
            task.record.update(status="blocked", error=str(error))
            if task.nodes:
                write_json(task.record_dir / "missing-external-parts.json",
                           task.missing(task.selected(False) | task.selected(True)))
            task.save()
        print(f"[bootstrap] BLOCKED: {error}", file=sys.stderr, flush=True)
        return 1


if __name__ == "__main__":
    sys.exit(main())
