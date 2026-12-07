#!/usr/bin/env python3
"""Portable, fixed-source replay of the existing stage-index-two strict recipe.

This control never edits a proof source or executes checkpoint-supplied scripts.
It runs only in its dedicated Actions job.  Dependency checkpoints
remain inherited evidence; all five owned modules, including the independent consumer are compiled
fresh in this job with the retained -j1 -M8192 -DwarningAsError=true command.
"""

from __future__ import annotations

import argparse
import base64
import collections
import contextlib
import fcntl
import gzip
import hashlib
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tarfile
import time
import traceback
import urllib.error
import urllib.request
import uuid
import zipfile


PARTS = (".olean", ".olean.private", ".olean.server", ".ir", ".ilean", ".ir.sig")
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
FLAGS = ("-j1", "-M8192", "-DwarningAsError=true")
PROOF = "9c706ccee7badf75ff0686f3cfc9839e5ee3d97b"
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
REPOSITORY = "gexahedron/unit-vector-flows-lean"
ROOT_PREFIX = "JainFirst.Unconditional.NativeStageIndexTwoBreaking."
PREFIX_PACKAGES = {
    "Mathlib": "mathlib", "TauCeti": "TauCeti", "Aesop": "aesop",
    "Batteries": "batteries", "Qq": "Qq", "Plausible": "plausible",
    "ImportGraph": "importGraph", "ProofWidgets": "proofwidgets",
    "LeanSearchClient": "LeanSearchClient", "Cli": "Cli",
}
CI_KEYS = (
    "GITHUB_REPOSITORY", "GITHUB_REPOSITORY_ID", "GITHUB_SHA", "GITHUB_REF",
    "GITHUB_HEAD_REF", "GITHUB_BASE_REF", "GITHUB_EVENT_NAME", "GITHUB_RUN_ID",
    "GITHUB_RUN_ATTEMPT", "GITHUB_JOB", "GITHUB_WORKFLOW_REF", "GITHUB_WORKFLOW_SHA",
    "STAGE_INDEX_TWO_CONTROL_SHA", "STAGE_INDEX_TWO_WORKFLOW_SHA",
    "STAGE_INDEX_TWO_WORKFLOW_REF", "STAGE_INDEX_TWO_BASE_SHA",
)


def require(condition, message):
    if not condition:
        raise RuntimeError(message)


def read_json(path):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, "Duplicate JSON key: " + key)
            result[key] = value
        return result
    return json.loads(Path(path).read_bytes(), object_pairs_hook=unique,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError(value)))


def atomic_bytes(path, data):
    path = Path(path)
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_name(path.name + ".writing-" + uuid.uuid4().hex)
    try:
        with temporary.open("xb") as stream:
            stream.write(data)
            stream.flush()
            os.fsync(stream.fileno())
        os.replace(temporary, path)
    finally:
        temporary.unlink(missing_ok=True)


def write_json(path, value):
    atomic_bytes(path, (json.dumps(value, indent=2, sort_keys=True) + "\n").encode())


HASHES = {}


def sha(path, force=False):
    path = Path(path)
    before = path.stat()
    signature = lambda st: (st.st_dev, st.st_ino, st.st_size, st.st_mtime_ns, st.st_ctime_ns)
    key = (str(path), signature(before))
    if not force and key in HASHES:
        return HASHES[key]
    h = hashlib.sha256()
    with path.open("rb") as stream:
        for block in iter(lambda: stream.read(1024 * 1024), b""):
            h.update(block)
    require(signature(before) == signature(path.stat()), "File changed during hashing: " + str(path))
    HASHES[key] = h.hexdigest()
    return h.hexdigest()


def file_record(path):
    path = Path(path)
    return {"path": str(path), "bytes": path.stat().st_size, "sha256": sha(path)}


def memory_mib():
    for line in Path("/proc/meminfo").read_text().splitlines():
        if line.startswith("MemAvailable:"):
            return int(line.split()[1]) // 1024
    raise RuntimeError("No MemAvailable reading")


def resource_sample(path):
    oom = next((int(line.split()[1]) for line in Path("/proc/vmstat").read_text().splitlines()
                if line.startswith("oom_kill ")), None)
    return {"unix_time": time.time(), "disk_free_bytes": shutil.disk_usage(path).free,
            "available_memory_mib": memory_mib(), "host_oom_kill_counter": oom}


def safe_relative(name):
    path = PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts and str(path) == name,
            "Unsafe or noncanonical archive path: " + name)
    return path


class HashingReader:
    def __init__(self, source):
        self.source, self.digest, self.bytes = source, hashlib.sha256(), 0
    def read(self, size=-1):
        data = self.source.read(size)
        self.digest.update(data)
        self.bytes += len(data)
        return data


class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, request, fp, code, message, headers, new_url):
        return None


def request(url, token=None, accept="application/vnd.github+json", redirects=True):
    headers = {"User-Agent": "stage-index-two-verification-9efd", "Accept": accept}
    if token:
        require(url.startswith("https://api.github.com/"), "Token destination is not GitHub API")
        headers["Authorization"] = "Bearer " + token
        headers["X-GitHub-Api-Version"] = "2022-11-28"
    opener = urllib.request.build_opener() if redirects else urllib.request.build_opener(NoRedirect())
    for attempt in range(5):
        try:
            return opener.open(urllib.request.Request(url, headers=headers), timeout=90)
        except urllib.error.HTTPError as error:
            if error.code not in (429, 500, 502, 503, 504) or attempt == 4:
                raise
            time.sleep(min(5 * 2 ** attempt, 40))


def download(url, destination, digest, size, token=None):
    """Never forward a GitHub token to the signed artifact storage redirect."""
    if token:
        try:
            response = request(url, token, accept="application/vnd.github+json", redirects=False)
        except urllib.error.HTTPError as error:
            require(error.code in (301, 302, 303, 307, 308), "Artifact download did not redirect")
            location = error.headers.get("Location", "")
            require(location.startswith("https://"), "Non-HTTPS artifact redirect")
            response = request(location, accept="application/octet-stream")
    else:
        response = request(url, accept="application/octet-stream")
    destination.parent.mkdir(parents=True, exist_ok=True)
    temporary = destination.with_suffix(destination.suffix + ".download")
    h, length = hashlib.sha256(), 0
    try:
        with response, temporary.open("xb") as stream:
            while block := response.read(1024 * 1024):
                length += len(block)
                require(length <= size, "Download exceeds pinned size")
                h.update(block)
                stream.write(block)
        require(length == size and h.hexdigest() == digest, "Pinned download digest/size mismatch")
        os.replace(temporary, destination)
    finally:
        temporary.unlink(missing_ok=True)


class Verification:
    def __init__(self, args):
        self.args = args
        self.script = Path(__file__).absolute()
        self.controls = self.script.parent
        self.plan_path = Path(args.plan).absolute()
        self.plan = read_json(self.plan_path)
        self.repo = Path(args.proof_root).absolute()
        self.work = Path(args.work_root).absolute()
        self.build = self.work / "build"
        self.evidence = self.work / "evidence"
        self.output = self.build / "lib/lean"
        self.receipts = self.build / "receipts"
        self.logs = self.build / "logs"
        self.sdk = self.work / "toolchain/lean-4.36.0-linux"
        self.lean = self.sdk / "bin/lean"
        self.lake = self.sdk / "bin/lake"
        self.packages = self.repo / ".lake/packages"
        self.required = set(self.plan["roots"]) | {self.plan["consumer"]["module"]}
        self.ci = {key: os.environ.get(key) for key in CI_KEYS}
        require(os.environ.get("GITHUB_ACTIONS") == "true", "No local execution: dedicated Actions job required")
        require(self.plan["schema"] == "stage-index-two-validation-plan/v1" and
                self.plan["proof_commit"] == PROOF and self.plan["repository"] == REPOSITORY and
                self.ci["GITHUB_REPOSITORY"] == REPOSITORY, "Wrong fixed-source plan or repository")
        require(self.ci["STAGE_INDEX_TWO_BASE_SHA"] == PROOF, "Fixed proof base changed")
        require(self.plan["compiler"]["lean_binary_sha256"] == COMPILER, "Compiler plan changed")
        require(self.plan["strict_policy"]["compiler_arguments"] == list(FLAGS) and
                self.plan["strict_policy"]["required_output_suffixes"] == list(PARTS) and
                len(self.required) == 5 and len(set(self.plan["roots"])) == 4,
                "Strict command or five fresh targets changed")
        require(not self.work.is_symlink() and not self.repo.is_symlink() and
                self.work != self.repo and not self.work.is_relative_to(self.repo) and
                not self.repo.is_relative_to(self.work), "Proof and private build roots must be distinct")
        for p in (self.work, self.build, self.evidence, self.output, self.receipts, self.logs):
            p.mkdir(parents=True, exist_ok=True)
        self.env = os.environ.copy()
        for key in list(self.env):
            if ("TOKEN" in key or key.startswith(("MATHLIB_CACHE_", "LAKE_CACHE_")) or
                key in {"LEAN_PATH", "LEAN_SRC_PATH", "LEAN_SYSROOT", "LAKE_CONFIG",
                        "LAKE_ARTIFACT_CACHE", "LAKE_RESTORE_ARTIFACTS"}):
                self.env.pop(key)
        self.env.update({"PATH": str(self.sdk / "bin") + os.pathsep + self.env.get("PATH", ""),
                         "LEAN_NUM_THREADS": "1", "GIT_TERMINAL_PROMPT": "0",
                         "MATHLIB_NO_CACHE_ON_UPDATE": "1"})
        self.nodes = {}
        self.commands = []
        self.identity = None

    def command(self, name, args, cwd=None, timeout=600, env=None):
        logdir = self.evidence / "setup-logs"
        logdir.mkdir(exist_ok=True)
        log = logdir / (name + ".log")
        require(not log.exists(), "Setup command log already exists: " + name)
        argv = [str(x) for x in args]
        entry = {"name": name, "command": argv, "cwd": str(cwd or self.repo),
                 "started_unix": time.time(), "timeout_seconds": timeout, "log": str(log)}
        self.commands.append(entry)
        write_json(self.evidence / "setup-commands.json", self.commands)
        print("SETUP " + name, flush=True)
        with log.open("xb") as stream:
            result = subprocess.run(argv, cwd=cwd or self.repo, env=env or self.env,
                                    stdout=stream, stderr=subprocess.STDOUT, timeout=timeout)
        entry.update(exit_code=result.returncode, finished_unix=time.time(), log_sha256=sha(log))
        write_json(self.evidence / "setup-commands.json", self.commands)
        require(result.returncode == 0, name + " failed; original log retained at " + str(log))
        return log.read_text(errors="replace")

    def git(self, root, *args):
        return subprocess.check_output(["git", "-C", str(root), *args], env=self.env, text=True).strip()

    def clean_identity(self, root, expected):
        require(self.git(root, "rev-parse", "HEAD") == expected, "Git revision differs: " + str(root))
        require(not self.git(root, "status", "--porcelain", "--untracked-files=no"),
                "Tracked sources modified: " + str(root))
        return {"head": expected, "tree": self.git(root, "rev-parse", "HEAD^{tree}")}

    def verify_sources(self):
        identity = self.clean_identity(self.repo, PROOF)
        for relative, digest in {**self.plan["source_sha256"], **self.plan["configuration_sha256"]}.items():
            require(sha(self.repo / relative, force=True) == digest, "Pinned source/config differs: " + relative)
        return identity

    def initialize(self):
        require(not (self.evidence / "identity.json").exists(), "Fresh Actions work directory required")
        source = self.verify_sources()
        helper = Path(self.git(self.controls, "rev-parse", "--show-toplevel"))
        head = self.git(helper, "rev-parse", "HEAD")
        require(head == self.ci["STAGE_INDEX_TWO_CONTROL_SHA"], "Helper checkout is not the event head")
        self.clean_identity(helper, head)
        def tree(root):
            rows = self.git(root, "ls-tree", "-r", "HEAD").splitlines()
            return {row.split("\t", 1)[1]: row.split("\t", 1)[0] for row in rows
                    if row.split("\t", 1)[1] not in self.plan["control_paths"]}
        require(tree(helper) == tree(self.repo), "Helper changes files outside its exact control paths")
        self.identity = {"schema": "stage-index-two-ci-identity/v1", "proof_commit": PROOF,
                         "proof_tree": source["tree"], "helper_commit": head,
                         "helper_tree": self.git(helper, "rev-parse", "HEAD^{tree}"),
                         "ci": self.ci, "proof_root": str(self.repo), "build_root": str(self.build),
                         "work_root": str(self.work), "control_root": str(helper),
                         "created_unix": time.time(), "script_sha256": sha(self.script),
                         "plan_sha256": sha(self.plan_path),
                         "attempt_id_definition": "run_id/run_attempt/job/module/1; exactly one fresh compiler invocation per module"}
        write_json(self.evidence / "identity.json", self.identity)
        for relative in self.plan["control_paths"]:
            path = helper / relative
            require(path.is_file() and not path.is_symlink(), "Missing regular control file: " + relative)
            atomic_bytes(self.evidence / "controls" / relative, path.read_bytes())
        for relative in {**self.plan["source_sha256"], **self.plan["configuration_sha256"]}:
            atomic_bytes(self.evidence / "proof-sources" / relative, (self.repo / relative).read_bytes())
        write_json(self.evidence / "initial-resources.json", resource_sample(self.work))
        workflow_sha = self.ci["STAGE_INDEX_TWO_WORKFLOW_SHA"]
        require(bool(re.fullmatch(r"[0-9a-f]{40}", workflow_sha or "")), "Missing actual workflow revision")
        raw, provider = self.github_json("/contents/" + self.plan["workflow_path"] + "?ref=" + workflow_sha)
        require(provider["type"] == "file" and provider["encoding"] == "base64", "Unexpected workflow provider format")
        executed = base64.b64decode(provider["content"])
        git_blob = hashlib.sha1(b"blob " + str(len(executed)).encode() + b"\0" + executed).hexdigest()
        require(git_blob == provider["sha"] and executed == (helper / self.plan["workflow_path"]).read_bytes(),
                "Actually executed workflow bytes differ from reviewed helper workflow")
        atomic_bytes(self.evidence / "workflow-provider.json", raw)
        atomic_bytes(self.evidence / "executed-workflow.yml", executed)
        write_json(self.evidence / "workflow-binding.json", {"workflow_ref": workflow_sha,
                    "workflow_path": self.plan["workflow_path"], "git_blob_sha1": git_blob,
                    "sha256": hashlib.sha256(executed).hexdigest(), "helper_commit": head,
                    "provider": file_record(self.evidence / "workflow-provider.json"),
                    "actual_bytes": file_record(self.evidence / "executed-workflow.yml"),
                    "helper_bytes_equal": True})
        self.hosted_disk_reserve()

    def hosted_disk_reserve(self):
        """Reviewed deletion of unused tools on this fresh, owned hosted runner only."""
        allowed = ["/usr/share/dotnet", "/usr/local/lib/android", "/opt/ghc",
                   "/usr/local/.ghcup", "/opt/hostedtoolcache/CodeQL"]
        require(os.environ.get("GITHUB_ACTIONS") == "true" and
                os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted" and
                os.environ.get("RUNNER_OS") == "Linux" and os.environ.get("RUNNER_ARCH") == "X64",
                "Scoped cleanup requires this fresh Linux x86_64 GitHub-hosted runner")
        require(self.plan["hosted_cleanup_allowlist"] == allowed and
                self.plan["target_free_bytes"] == 20 * 1024 ** 3, "Cleanup plan differs from reviewed literal allowlist")
        record = {"schema": "stage-index-two-hosted-tool-cleanup/v1", "guards": {
                  key: os.environ.get(key) for key in ("GITHUB_ACTIONS", "RUNNER_ENVIRONMENT", "RUNNER_OS", "RUNNER_ARCH")},
                  "target_free_bytes": 20 * 1024 ** 3, "before": resource_sample(self.work), "operations": []}
        path = self.evidence / "hosted-tool-cleanup.json"
        write_json(path, record)
        for literal in allowed:
            if shutil.disk_usage(self.work).free >= record["target_free_bytes"]:
                break
            target = Path(literal)
            if target.is_symlink() or not target.is_dir() or target.resolve() != target:
                record["operations"].append({"path": literal, "operation": "skip_absent_symlink_or_unexpected_resolution"})
                write_json(path, record)
                continue
            require(not self.repo.is_relative_to(target) and not self.work.is_relative_to(target) and
                    not self.controls.is_relative_to(target), "Cleanup overlaps proof/control/private runtime")
            measured = subprocess.check_output(["sudo", "-n", "du", "-sx", "--block-size=1", "--", literal],
                                               env=self.env, text=True)
            operation = {"path": literal, "allocated_bytes_before": int(measured.split()[0]),
                         "before": resource_sample(self.work), "command": ["sudo", "-n", "rm", "-rf", "--", literal],
                         "scope": "Unused preinstalled tool on this disposable hosted runner only"}
            record["operations"].append(operation)
            write_json(path, record)
            completed = subprocess.run(operation["command"], env=self.env)
            operation.update(exit_code=completed.returncode, after=resource_sample(self.work))
            write_json(path, record)
            require(completed.returncode == 0 and not target.exists(), "Hosted tool cleanup did not complete")
        record["after"] = resource_sample(self.work)
        record["reserve_met"] = record["after"]["disk_free_bytes"] >= record["target_free_bytes"]
        write_json(path, record)
        require(record["reserve_met"], "20 GiB setup reserve unavailable after bounded approved hosted-tool cleanup")

    def toolchain(self):
        pin = self.plan["compiler"]
        destination = self.work / "downloads/lean-4.36.0-linux.tar.zst"
        download(pin["release_url"], destination, pin["release_sha256"], pin["release_bytes"])
        self.sdk.parent.mkdir(exist_ok=True)
        self.command("unpack-official-toolchain", ["tar", "--zstd", "-xf", destination,
                                                   "-C", self.sdk.parent], cwd=self.work)
        require(sha(self.lean) == COMPILER, "Official compiler binary SHA256 differs")
        version = self.command("lean-version", [self.lean, "--version"], cwd=self.work)
        require("version 4.36.0" in version and "611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9" in version,
                "Unexpected compiler version")
        write_json(self.evidence / "compiler.json", {"release": pin, "lean": file_record(self.lean),
                    "lake": file_record(self.lake), "version_output": version,
                    "distribution_scope": "Official pinned Linux x86_64 release, including builtin module artifacts"})
        destination.unlink()  # Original identity and public release URL remain recorded.

    def checkout_packages(self):
        manifest = read_json(self.repo / "lake-manifest.json")
        require(len(manifest["packages"]) == 10, "Unexpected package count")
        identities = {}
        self.packages.mkdir(parents=True, exist_ok=True)
        for entry in manifest["packages"]:
            name, revision, url = entry["name"], entry["rev"], entry["url"]
            require(entry["type"] == "git" and entry.get("subDir") is None and
                    re.fullmatch(r"[0-9a-f]{40}", revision) and url.startswith("https://github.com/") and
                    name in set(PREFIX_PACKAGES.values()), "Unexpected package pin")
            root = self.packages / name
            require(not root.exists(), "Fresh package checkout required")
            self.command("git-init-" + name, ["git", "init", root])
            self.command("git-remote-" + name, ["git", "-C", root, "remote", "add", "origin", url])
            self.command("git-fetch-" + name, ["git", "-C", root, "fetch", "--depth=1", "--no-tags", "origin", revision])
            self.command("git-checkout-" + name, ["git", "-C", root, "checkout", "--detach", revision])
            identities[name] = {"url": url, "revision": revision, "root": str(root),
                                **self.clean_identity(root, revision),
                                "configuration_sha256": {str(p): sha(p) for c in (*CONFIGS, "lakefile.lean")
                                                         if (p := root / c).is_file()}}
        shared = self.packages / "TauCeti/.lake/packages"
        shared.parent.mkdir(exist_ok=True)
        require(not shared.exists(), "Unexpected nested TauCeti packages")
        shared.symlink_to(self.packages, target_is_directory=True)
        for name in ("mathlib", "TauCeti"):
            nested = read_json(self.packages / name / "lake-manifest.json")
            require(all(e["name"] in identities and e["rev"] == identities[e["name"]]["revision"]
                        for e in nested["packages"]), "Nested dependency revisions differ")
        write_json(self.evidence / "packages.json", identities)
        self.set_lean_path()

    def set_lean_path(self):
        names = sorted(e["name"] for e in read_json(self.repo / "lake-manifest.json")["packages"])
        self.env["LEAN_PATH"] = os.pathsep.join([str(self.output), *[
            str(self.packages / name / ".lake/build/lib/lean") for name in names]])

    def closure(self):
        bases = {"JainFirst": self.repo, **{prefix: self.packages / name
                                          for prefix, name in PREFIX_PACKAGES.items()}}
        parser = self.controls / "ImportHeaders.lean"
        process = subprocess.Popen([str(self.lean), "--run", str(parser)], cwd=self.repo,
                                   env=self.env, stdin=subprocess.PIPE, stdout=subprocess.PIPE,
                                   stderr=subprocess.PIPE, text=True, bufsize=1)
        todo = list(self.plan["roots"]) + [self.plan["consumer"]["module"]]
        try:
            while todo:
                module = todo.pop()
                if module in self.nodes:
                    continue
                if module == self.plan["consumer"]["module"]:
                    base, source = self.repo, self.repo / self.plan["consumer"]["source"]
                else:
                    base = bases.get(module.split(".")[0])
                    if base is None:  # Init/Lean/Std are covered by the pinned SDK distribution.
                        continue
                    source = base / (module.replace(".", "/") + ".lean")
                require(source.is_file(), "Missing source in actual closure: " + str(source))
                process.stdin.write(str(source) + "\n")
                process.stdin.flush()
                line = process.stdout.readline()
                require(bool(line), "Real Lean import parser ended prematurely")
                header = json.loads(line)
                require(header["ok"], "Actual Lean import parse failed: " + str(source))
                imports = [row[0] for row in header["imports"]]
                self.nodes[module] = {"source": str(source), "root": str(base), "imports": imports,
                                      "import_records": header["imports"], "source_sha256": sha(source)}
                todo.extend(imports)
        finally:
            process.stdin.close()
            stderr = process.stderr.read()
            code = process.wait()
        require(code == 0 and not stderr, "Header parser failed: " + stderr)
        project = {m for m in self.nodes if m.startswith("JainFirst.")}
        external = set(self.nodes) - project - {self.plan["consumer"]["module"]}
        require(len(project) == self.plan["expected_project_modules"] == 2091 and
                0 < len(external) <= self.plan["maximum_external_modules"] == 12000,
                "Pinned project closure or bounded external closure changed")
        write_json(self.evidence / "closure.json", {"roots": self.plan["roots"],
                    "consumer": self.plan["consumer"], "parser": file_record(parser),
                    "project_count": len(project), "external_count": len(external), "nodes": self.nodes})

    def stem(self, module):
        node = self.nodes[module]
        root = self.output if (module.startswith("JainFirst.") or module in self.required) else (
            Path(node["root"]) / ".lake/build/lib/lean")
        return root / module.replace(".", "/")

    def outputs(self, module):
        return [Path(str(self.stem(module)) + suffix) for suffix in PARTS]

    def input_paths(self, module):
        result = {Path(self.nodes[module]["source"]), *(self.repo / name for name in CONFIGS)}
        for dep in self.nodes[module]["imports"]:
            if dep in self.nodes:
                result.add(Path(self.nodes[dep]["source"]))
                result.update(self.outputs(dep))
        return result

    def snapshot(self, module):
        return {str(p): sha(p) for p in sorted(self.input_paths(module))}

    def external_cache(self):
        external = {m for m in self.nodes if not m.startswith("JainFirst.") and m not in self.required}
        mathlib = {m for m in external if not m.startswith("TauCeti.")}
        tau = external - mathlib
        def frontier(selected):
            imported = {d for m in selected for d in self.nodes[m]["imports"] if d in selected}
            return sorted(selected - imported)
        env = self.env.copy()
        env.update({"MATHLIB_CACHE_DIR": str(self.work / "cache-downloads/mathlib"),
                    "MATHLIB_CACHE_PARALLEL_MAX": "8", "LAKE_CACHE_DIR": str(self.work / "cache-downloads/lake"),
                    "LAKE_RESTORE_ARTIFACTS": "true", "LEAN_NUM_THREADS": "8", "RAYON_NUM_THREADS": "4"})
        write_json(self.evidence / "external-cache-request.json", {
            "mathlib_modules": sorted(mathlib), "mathlib_frontier": frontier(mathlib),
            "tauceti_modules": sorted(tau), "tauceti_frontier": frontier(tau),
            "scope": "Official pinned caches; only Mathlib cache tooling and Lake configuration may be bootstrapped. No external proof source-build fallback."})
        self.command("mathlib-cache", [self.lake, "--no-cache", "exe", "cache", "get",
                     "--repo=leanprover-community/mathlib4", "--cache-from=master", *frontier(mathlib)],
                     timeout=2400, env=env)
        require(all(p.is_file() for m in mathlib for p in self.outputs(m)), "Official Mathlib cache missing required parts")
        config = self.work / "tauceti-cache.toml"
        atomic_bytes(config, b'cache.defaultService = "tauceti-public"\n\n[[cache.service]]\n'
                            b'name = "tauceti-public"\nkind = "s3"\n'
                            b'artifactEndpoint = "https://cache.taucetiproject.org/artifacts"\n'
                            b'revisionEndpoint = "https://cache.taucetiproject.org/revisions"\n')
        env["LAKE_CONFIG"] = str(config)
        pin = read_json(self.evidence / "packages.json")["TauCeti"]["revision"]
        self.command("tauceti-mappings", [self.lake, "cache", "get", "--mappings-only",
                     "--service=tauceti-public", "--repo=TauCetiProject/TauCeti", "--rev=" + pin,
                     "--toolchain=leanprover/lean4:v4.36.0"], cwd=self.packages / "TauCeti", timeout=600, env=env)
        self.command("tauceti-cache", [self.lake, "--no-build", "--try-cache", "build",
                     *("+" + m + ":olean" for m in frontier(tau))],
                     cwd=self.packages / "TauCeti", timeout=2400, env=env)
        require(all(p.is_file() for m in external for p in self.outputs(m)), "Official external cache missing required six-part outputs")
        inventory = {m: {"source": self.nodes[m]["source"], "root": self.nodes[m]["root"],
                        "source_sha256": sha(self.nodes[m]["source"]),
                        "outputs": {s: file_record(p) for s, p in zip(PARTS, self.outputs(m))}}
                     for m in sorted(external)}
        write_json(self.evidence / "external-inputs.json", inventory)
        atomic_bytes(self.evidence / "tauceti-cache.toml", config.read_bytes())
        # Lake can hard-link extracted backing files.  Remove only literal compressed
        # .ltar download entries, never directories or unknown backing-file suffixes.
        removed = []
        for path in (self.work / "cache-downloads").rglob("*.ltar"):
            if path.is_file() and not path.is_symlink():
                removed.append({"path": str(path), "bytes": path.stat().st_size})
                path.unlink()
        write_json(self.evidence / "external-download-cleanup.json", {
            "scope": "Only redundant literal .ltar downloads after exact six-output verification", "removed": removed})
        self.verify_sources()
        for name, row in read_json(self.evidence / "packages.json").items():
            require(self.clean_identity(self.packages / name, row["revision"])["tree"] == row["tree"],
                    "External source tree changed during cache retrieval")

    def github_json(self, suffix):
        token = os.environ.get("GITHUB_TOKEN")
        require(bool(token), "Read-only artifact token is required only in prepare")
        with request("https://api.github.com/repos/" + REPOSITORY + suffix, token=token) as response:
            raw = response.read()
        return raw, json.loads(raw)

    def checkpoint_download(self):
        """Use exactly one explicit checkpoint source, never a hidden mixed cache."""
        chosen = None
        unavailable = []
        for pin in self.plan["checkpoints"]:
            try:
                raw, provider = self.github_json("/actions/artifacts/" + str(pin["artifact_id"]))
            except urllib.error.HTTPError as error:
                if error.code not in (404, 410):
                    raise
                unavailable.append({"checkpoint": pin["name"], "artifact_id": pin["artifact_id"],
                                    "http_status": error.code, "observed_unix": time.time()})
                continue
            require(provider["id"] == pin["artifact_id"] and provider["name"] == pin["artifact_name"] and
                    provider["size_in_bytes"] == pin["zip_bytes"] and
                    provider["digest"] == "sha256:" + pin["zip_sha256"] and not provider["expired"] and
                    provider["workflow_run"]["id"] == pin["run_id"] and
                    provider["workflow_run"]["head_sha"] == pin["workflow_head"] and
                    provider["workflow_run"]["repository_id"] == self.plan["repository_id"],
                    "Checkpoint provider identity mismatch")
            root = self.evidence / "cache" / pin["name"]
            root.mkdir(parents=True)
            atomic_bytes(root / "provider.json", raw)
            run_raw, run = self.github_json("/actions/runs/" + str(pin["run_id"]))
            require(run["id"] == pin["run_id"] and run["run_attempt"] == pin["run_attempt"] and
                    run["head_sha"] == pin["workflow_head"] and run["event"] == pin["event"] and
                    run["conclusion"] == pin["producer_run_conclusion"] and
                    run["repository"]["id"] == self.plan["repository_id"], "Original run identity mismatch")
            atomic_bytes(root / "run.json", run_raw)
            jobs_raw, jobs = self.github_json("/actions/runs/" + str(pin["run_id"]) + "/jobs?per_page=100")
            rows = [j for j in jobs["jobs"] if j["id"] == pin["job_id"]]
            require(len(rows) == 1 and rows[0]["conclusion"] == pin["producer_job_conclusion"],
                    "Original producer job identity mismatch")
            atomic_bytes(root / "jobs.json", jobs_raw)
            destination = self.work / "downloads" / (pin["name"] + "-checkpoint.zip")
            require(shutil.disk_usage(self.work).free > pin["zip_bytes"] + 5 * 1024 ** 3,
                    "Insufficient disk for authenticated checkpoint staging")
            download("https://api.github.com/repos/" + REPOSITORY + "/actions/artifacts/" +
                     str(pin["artifact_id"]) + "/zip", destination, pin["zip_sha256"], pin["zip_bytes"],
                     token=os.environ["GITHUB_TOKEN"])
            chosen = (pin, root, destination)
            break
        write_json(self.evidence / "checkpoint-selection.json", {
            "selected": None if chosen is None else chosen[0]["name"], "unavailable": unavailable,
            "policy": "One authenticated source only; primary fallback only for explicit HTTP404/410 unavailability, never for a hash/input failure"})
        require(chosen is not None, "No pinned checkpoint is available")
        return chosen

    def normalized_old_input(self, original, old_cwd):
        require(original.startswith(old_cwd + "/"), "Unexpected original input root")
        relative = original[len(old_cwd) + 1:]
        safe_relative(relative)
        prefix = ".lake/build/lib/lean/"
        return str(self.output / relative[len(prefix):]) if relative.startswith(prefix) else str(self.repo / relative)

    def restore_checkpoint(self):
        pin, root, archive_path = self.checkpoint_download()
        staged = self.work / "checkpoint-staging"
        stage_parts = staged / "outputs"
        raw_receipts, raw_logs = root / "raw-receipts", root / "raw-logs"
        for p in (stage_parts, raw_receipts, raw_logs):
            p.mkdir(parents=True)
        project = {m for m in self.nodes if m.startswith("JainFirst.")}
        prefix = "unit-vector-flows-lean/.lake/build/lib/lean/"
        with zipfile.ZipFile(archive_path) as z:
            require(len(z.namelist()) == len(set(z.namelist())), "Duplicate ZIP members")
            inventory_raw, archive_raw = z.read("inventory.json"), z.read("archive.json")
            require(hashlib.sha256(inventory_raw).hexdigest() == pin["inventory_sha256"], "Pinned inventory mismatch")
            inventory, archive = json.loads(inventory_raw), json.loads(archive_raw)
            require(archive["inventory_sha256"] == pin["inventory_sha256"] and
                    archive["archive_sha256"] == pin["inner_archive_sha256"] and
                    archive["archive_bytes"] == pin["inner_archive_bytes"], "Original archive binding differs")
            require(inventory["schema"] == "jain-transferable-project-checkpoint/v1" and
                    inventory["repository"] == REPOSITORY and
                    inventory["producer_marker"]["compiler_sha256"] == COMPILER and
                    inventory["producer_marker"]["source_commit"] == pin["proof_source"] and
                    str(inventory["producer_marker"]["run_id"]) == str(pin["run_id"]) and
                    inventory["export"]["head_sha"] == pin["workflow_head"], "Original inventory producer differs")
            atomic_bytes(root / "inventory.json", inventory_raw)
            atomic_bytes(root / "archive.json", archive_raw)
            candidates = set()
            source_rejected = {}
            for module in sorted(project & set(inventory["accepted_modules"]) - self.required):
                row = inventory["accepted_modules"][module]
                suffix = "/" + module.replace(".", "/") + ".lean"
                source_keys = [p for p in row["source_and_imports"] if p.endswith(suffix)]
                if len(source_keys) != 1 or row["source_and_imports"][source_keys[0]] != self.nodes[module]["source_sha256"]:
                    source_rejected[module] = "Current source differs from original receipt inventory"
                else:
                    candidates.add(module)
            seen, saved = set(), set()
            with z.open("project-checkpoint.tar.gz") as compressed:
                hashed = HashingReader(compressed)
                with tarfile.open(fileobj=hashed, mode="r|gz") as tar:
                    for member in tar:
                        safe_relative(member.name)
                        require(member.isfile() and member.name not in seen, "Nonregular or duplicate checkpoint member")
                        seen.add(member.name)
                        expected = inventory["files"].get(member.name)
                        require(expected is not None or member.name.endswith("inventory.json"), "Uninventoried checkpoint member")
                        destination = None
                        if member.name.startswith(prefix):
                            relative = member.name[len(prefix):]
                            suffix = next((s for s in sorted(PARTS, key=len, reverse=True) if relative.endswith(s)), None)
                            if suffix:
                                module = relative[:-len(suffix)].replace("/", ".")
                                if module in candidates:
                                    destination = stage_parts / relative
                        elif member.name.startswith("build/receipts/") and member.name.endswith(".json"):
                            module = PurePosixPath(member.name).stem
                            if module in candidates:
                                destination = raw_receipts / (module + ".json")
                        elif member.name.startswith("build/logs/") and member.name.endswith(".log"):
                            module = PurePosixPath(member.name).stem
                            if module in candidates:
                                destination = raw_logs / (module + ".log")
                        h, length = hashlib.sha256(), 0
                        with contextlib.ExitStack() as stack:
                            source = stack.enter_context(tar.extractfile(member))
                            output = None
                            if destination:
                                destination.parent.mkdir(parents=True, exist_ok=True)
                                output = stack.enter_context(destination.open("xb"))
                            for block in iter(lambda: source.read(1024 * 1024), b""):
                                h.update(block)
                                length += len(block)
                                if output:
                                    output.write(block)
                        if expected:
                            require(expected == {"bytes": length, "sha256": h.hexdigest()}, "Checkpoint original byte mismatch")
                        if destination:
                            require(expected is not None, "Selected member lacks original inventory identity")
                            saved.add(member.name)
                while hashed.read(1024 * 1024):
                    pass
                require(hashed.bytes == pin["inner_archive_bytes"] and
                        hashed.digest.hexdigest() == pin["inner_archive_sha256"], "Inner original archive differs")
            require(set(inventory["files"]) <= seen, "Original checkpoint inventory not fully verified")

        # Complete current input-key and byte checks precede any adoption.
        good, rejected, rows = set(), dict(source_rejected), {}
        for module in sorted(candidates):
            try:
                path, log = raw_receipts / (module + ".json"), raw_logs / (module + ".log")
                q = read_json(path)
                require(q["module"] == module and q["exit_code"] == 0 and q["stable"] is True and
                        q["all_six_artifacts"] is True and q["source_and_imports_before"] == q["source_and_imports_after"],
                        "Not a successful stable original receipt")
                require(q["compilerDistribution"] == {"release": "v4.36.0", "lean_binary_sha256": COMPILER} and
                        q["packageOptions"] == [] and q["packageConfiguration"] == {} and
                        q["source_and_imports_after"] == inventory["accepted_modules"][module]["source_and_imports"],
                        "Original compiler/options/inventory input mismatch")
                old_cwd = q["cwd"]
                original_stem = old_cwd + "/.lake/build/lib/lean/" + module.replace(".", "/")
                command = q["command"]
                require(command[1] == "-j1" and command[2] in ("-M4096", "-M6144", "-M8192", "-M10000") and
                        command[3:] == (["-DwarningAsError=true"] if q["warningAsError"] else []) +
                        ["-o", original_stem + ".olean", "-i", original_stem + ".ilean",
                         old_cwd + "/" + module.replace(".", "/") + ".lean"], "Original argv does not match allowed recipe")
                require(sha(log) == q["log_sha256"], "Original log mismatch")
                mapped = {self.normalized_old_input(p, old_cwd): digest for p, digest in q["source_and_imports_after"].items()}
                require(len(mapped) == len(q["source_and_imports_after"]) and
                        set(mapped) == {str(p) for p in self.input_paths(module)}, "Actual parsed input-key set differs")
                for current, digest in mapped.items():
                    path = Path(current)
                    actual = stage_parts / path.relative_to(self.output) if path.is_relative_to(self.output) else path
                    require(actual.is_file() and sha(actual) == digest, "Current source/config/import artifact differs: " + current)
                require(set(q["artifacts"]) == {original_stem + s for s in PARTS}, "Original six-output key set differs")
                for suffix in PARTS:
                    part = stage_parts / (module.replace(".", "/") + suffix)
                    original = inventory["files"][prefix + module.replace(".", "/") + suffix]
                    require(part.is_file() and sha(part) == q["artifacts"][original_stem + suffix] == original["sha256"] and
                            part.stat().st_size == original["bytes"], "Original output bytes differ")
                rows[module] = {"mapped_inputs": mapped, "original_cwd": old_cwd}
                good.add(module)
            except (OSError, KeyError, ValueError, RuntimeError) as error:
                rejected[module] = str(error)
        while True:
            closed = {m for m in good if all(not d.startswith("JainFirst.") or d in good for d in self.nodes[m]["imports"])}
            if closed == good:
                break
            for m in good - closed:
                rejected[m] = "A current project ancestor was not accepted from this same checkpoint"
            good = closed
        if pin["name"] == "ordinary":
            require(len(good) == self.plan["expected_ordinary_candidates"], "Ordinary exact cache coverage differs; review before widening fresh scope")
        expected_fresh = self.required | set(self.plan["fresh_dependencies"])
        actual_fresh = {m for m in self.nodes if m.startswith("JainFirst.") or m in self.required} - good
        require(actual_fresh == expected_fresh and len(expected_fresh) == 8,
                "Fresh dependency scope differs; no unreviewed rebuild permitted: " +
                json.dumps({"unexpected": sorted(actual_fresh - expected_fresh),
                            "missing": sorted(expected_fresh - actual_fresh)}))
        require(not good & self.required, "Owned target appeared in inherited set")
        order, done = [], set()
        while good - done:
            ready = sorted(m for m in good - done if all(not d.startswith("JainFirst.") or d in done for d in self.nodes[m]["imports"]))
            require(bool(ready), "Accepted checkpoint input graph is cyclic")
            for module in ready:
                for suffix, destination in zip(PARTS, self.outputs(module)):
                    source = stage_parts / (module.replace(".", "/") + suffix)
                    require(not destination.exists(), "Refusing to overwrite any existing project output")
                    destination.parent.mkdir(parents=True, exist_ok=True)
                    os.replace(source, destination)
                require(self.snapshot(module) == rows[module]["mapped_inputs"], "Current inherited inputs differ after ordered adoption")
                done.add(module)
                order.append(module)
        write_json(root / "acceptance.json", {"schema": "stage-index-two-ci-checkpoint-acceptance/v1",
                    "checkpoint": pin, "compiler_sha256": COMPILER, "modules": order,
                    "zero_owned_reuse": True, "zero_output_overwrites": True,
                    "all_original_inventory_files_verified": len(inventory["files"]),
                    "selected_original_files_verified": len(saved), "source_candidate_count": len(candidates),
                    "rejected": rejected, "current_inputs": {
                        m: {"original_cwd": rows[m]["original_cwd"],
                            "entries": len(rows[m]["mapped_inputs"]),
                            "sha256": hashlib.sha256(json.dumps(rows[m]["mapped_inputs"], sort_keys=True,
                                                               separators=(",", ":")).encode()).hexdigest()}
                        for m in sorted(good)},
                    "metadata": {name: file_record(root / name) for name in
                                 ("provider.json", "run.json", "jobs.json", "inventory.json", "archive.json")},
                    "scope": "Inherited dependency evidence only; original raw receipts/logs are unchanged. Whole producer run conclusion is not proof acceptance."})
        write_json(self.evidence / "restoration.json", {"checkpoint": pin["name"], "modules": sorted(good),
                    "acceptance": file_record(root / "acceptance.json"), "no_mixed_checkpoint_sources": True})
        # Every selected member and the complete original archive have been checked.
        # Remove only this job's redundant downloaded archive and rejected staging.
        cleanup = {"original_zip": file_record(archive_path), "archive_identity_retained": True,
                   "discarded_unaccepted_staging": str(staged)}
        archive_path.unlink()
        shutil.rmtree(staged)
        write_json(root / "download-cleanup.json", cleanup)

    def prepare(self):
        self.initialize()
        self.toolchain()
        self.checkout_packages()
        self.closure()
        self.external_cache()
        self.restore_checkpoint()
        self.provenance()
        self.verify_sources()
        write_json(self.evidence / "prepared.json", {"schema": "stage-index-two-ci-prepared/v1",
                    "complete": True, "identity_sha256": sha(self.evidence / "identity.json"),
                    "closure_sha256": sha(self.evidence / "closure.json"),
                    "external_inputs_sha256": sha(self.evidence / "external-inputs.json"),
                    "restoration_sha256": sha(self.evidence / "restoration.json"),
                    "resources": resource_sample(self.work)})
        print("PREPARED: exact sources, compiler, external cache and inherited dependency inputs authenticated", flush=True)

    def load(self, require_prepared=True):
        self.identity = read_json(self.evidence / "identity.json")
        require(self.identity["proof_commit"] == PROOF and self.identity["ci"] == self.ci and
                self.identity["script_sha256"] == sha(self.script) and
                self.identity["plan_sha256"] == sha(self.plan_path), "Current phase identity differs from prepare")
        if require_prepared:
            prepared = read_json(self.evidence / "prepared.json")
            require(prepared["complete"] is True and
                    prepared["identity_sha256"] == sha(self.evidence / "identity.json") and
                    prepared["closure_sha256"] == sha(self.evidence / "closure.json") and
                    prepared["external_inputs_sha256"] == sha(self.evidence / "external-inputs.json") and
                    prepared["restoration_sha256"] == sha(self.evidence / "restoration.json"),
                    "Preparation state changed")
        if (self.evidence / "closure.json").is_file():
            self.nodes = read_json(self.evidence / "closure.json")["nodes"]
        self.set_lean_path()

    def module_provenance(self, module, kind, receipt=None, log=None, checkpoint=None):
        def exported_record(path, member):
            return {"member": member, "bytes": path.stat().st_size, "sha256": sha(path)}
        if receipt:
            rmember = str(receipt.relative_to(self.work))
            lmember = str(log.relative_to(self.work))
        outputs = {}
        for suffix, path in zip(PARTS, self.outputs(module)):
            if path.is_file():
                outputs[suffix] = {**file_record(path), "member": (
                    "fresh-outputs/" + module.replace(".", "/") + suffix if kind != "inherited" else None)}
        return {"kind": kind, "checkpoint": checkpoint,
                "receipt": exported_record(receipt, rmember) if receipt else None,
                "log": exported_record(log, lmember) if log and log.is_file() else None,
                "outputs": outputs, "source_sha256": sha(self.nodes[module]["source"]),
                "import_records": self.nodes[module]["import_records"]}

    def provenance(self):
        inherited, checkpoint = set(), None
        if (self.evidence / "restoration.json").is_file():
            restoration = read_json(self.evidence / "restoration.json")
            inherited, checkpoint = set(restoration["modules"]), restoration["checkpoint"]
        modules = {}
        for module in sorted(m for m in self.nodes if m.startswith("JainFirst.") or m in self.required):
            if module in inherited:
                root = self.evidence / "cache" / checkpoint
                modules[module] = self.module_provenance(module, "inherited", root / "raw-receipts" / (module + ".json"),
                                                         root / "raw-logs" / (module + ".log"), checkpoint)
            elif (self.receipts / (module + ".json")).is_file():
                receipt = self.receipts / (module + ".json")
                q = read_json(receipt)
                kind = "fresh" if q["exit_code"] == 0 and q["stable"] and q["all_six_artifacts"] else "failed"
                modules[module] = self.module_provenance(module, kind, receipt, self.logs / (module + ".log"))
            else:
                modules[module] = self.module_provenance(module, "pending")
        result = {"schema": "stage-index-two-ci-provenance/v1", "modules": modules,
                  "required_targets": sorted(self.required), "project_count": sum(m.startswith("JainFirst.") for m in modules)}
        write_json(self.evidence / "project-provenance.json", result)
        return result

    def fresh_current(self, module):
        path, log = self.receipts / (module + ".json"), self.logs / (module + ".log")
        require(path.is_file() and log.is_file(), "Fresh receipt/log missing: " + module)
        q = read_json(path)
        expected_command = [str(self.lean), *FLAGS, "-o", str(self.stem(module)) + ".olean",
                            "-i", str(self.stem(module)) + ".ilean", self.nodes[module]["source"]]
        require(q["schema"] == "stage-index-two-ci-fresh/v1" and q["module"] == module and
                q["run_identity"] == self.identity and q["exit_code"] == 0 and q["lean_exit_code"] == 0 and
                q["stable"] is True and q["all_six_artifacts"] is True and q["warningAsError"] is True and
                q["compiler_sha256"] == COMPILER and q["command"] == expected_command and
                q["cwd"] == str(self.repo) and q["LEAN_PATH"] == self.env["LEAN_PATH"] and
                q["LEAN_NUM_THREADS"] == "1" and q["import_records"] == self.nodes[module]["import_records"] and
                q["source_and_imports_before"] == q["source_and_imports_after"] == self.snapshot(module) and
                q["outputs"] == {str(p): sha(p) for p in self.outputs(module)} and q["log_sha256"] == sha(log),
                "Fresh current-run receipt does not match exact current inputs/command/outputs: " + module)
        return q

    def compile_one(self, module):
        require(not (self.receipts / (module + ".json")).exists() and
                not any(p.exists() for p in self.outputs(module)), "Fresh module already has a receipt or output: " + module)
        admission = resource_sample(self.work)
        require(admission["available_memory_mib"] >= 8192 and admission["disk_free_bytes"] >= 1024 ** 3,
                "Required isolated compiler reserve unavailable before " + module)
        require(sha(self.lean, force=True) == COMPILER, "Compiler changed before invocation")
        before = self.snapshot(module)
        command = [str(self.lean), *FLAGS, "-o", str(self.stem(module)) + ".olean",
                   "-i", str(self.stem(module)) + ".ilean", self.nodes[module]["source"]]
        attempt = "/".join([self.ci["GITHUB_RUN_ID"], self.ci["GITHUB_RUN_ATTEMPT"],
                            self.ci["GITHUB_JOB"], module, "1"])
        start = time.time()
        record = {"schema": "stage-index-two-ci-fresh/v1", "module": module,
                  "attempt_id": attempt, "invocation_number": 1, "run_identity": self.identity,
                  "command": command, "cwd": str(self.repo), "LEAN_PATH": self.env["LEAN_PATH"],
                  "LEAN_NUM_THREADS": "1", "warningAsError": True, "compiler_sha256": COMPILER,
                  "compilerDistribution": {"release": "v4.36.0", "lean_binary_sha256": COMPILER},
                  "launcher": {"kind": "direct fork/execve + wait4 under exclusive serial lock", "script_sha256": sha(self.script)},
                  "import_records": self.nodes[module]["import_records"],
                  "started_unix": start, "source_and_imports_before": before, "admission": admission,
                  "compiler_environment_contains_token": False}
        self.stem(module).parent.mkdir(parents=True, exist_ok=True)
        attempt_path = self.build / "attempts" / (module + ".json")
        write_json(attempt_path, record)
        log = self.logs / (module + ".log")
        print("START " + module + " [fresh strict current CI invocation]", flush=True)
        with (self.build / "compiler-serial.lock").open("a") as lock, log.open("xb") as stream:
            fcntl.flock(lock.fileno(), fcntl.LOCK_EX)
            pid = os.fork()
            if pid == 0:
                try:
                    os.chdir(self.repo)
                    os.dup2(stream.fileno(), 1)
                    os.dup2(stream.fileno(), 2)
                    null = os.open("/dev/null", os.O_RDONLY)
                    os.dup2(null, 0)
                    os.execve(command[0], command, self.env)
                except BaseException as error:
                    os.write(2, ("Compiler exec failed: " + repr(error) + "\n").encode())
                    os._exit(127)
            last_heartbeat = 0
            while True:
                finished, status, usage = os.wait4(pid, os.WNOHANG)
                if finished:
                    break
                if time.time() - last_heartbeat >= 30:
                    # Monitoring cannot abort a healthy compiler on a metadata-write failure.
                    print("RUNNING " + module + " " + str(round(time.time() - start, 1)) + "s", flush=True)
                    last_heartbeat = time.time()
                time.sleep(0.5)
            code = os.waitstatus_to_exitcode(status)
            fcntl.flock(lock.fileno(), fcntl.LOCK_UN)
        after = self.snapshot(module)
        outs = {str(p): sha(p) for p in self.outputs(module) if p.is_file()}
        record.update(finished_unix=time.time(), seconds=round(time.time() - start, 3),
                      exit_code=code, lean_exit_code=code, source_and_imports_after=after,
                      stable=before == after, outputs=outs, all_six_artifacts=len(outs) == 6,
                      log_sha256=sha(log), peak_rss_kib=usage.ru_maxrss,
                      resources={"user_cpu_seconds": usage.ru_utime, "system_cpu_seconds": usage.ru_stime,
                                 "major_faults": usage.ru_majflt, "minor_faults": usage.ru_minflt,
                                 "input_blocks": usage.ru_inblock, "output_blocks": usage.ru_oublock},
                      post_run=resource_sample(self.work))
        write_json(self.receipts / (module + ".json"), record)
        print("STAGE_INDEX_TWO_FRESH_RECEIPT " + json.dumps({
            "module": module, "attempt_id": attempt, "command": command,
            "exit_code": code, "stable": before == after, "all_six_artifacts": len(outs) == 6,
            "compiler_sha256": COMPILER, "source_sha256": self.nodes[module]["source_sha256"],
            "input_map_sha256": hashlib.sha256(json.dumps(before, sort_keys=True, separators=(",", ":")).encode()).hexdigest(),
            "outputs": outs, "log_sha256": record["log_sha256"],
            "receipt_sha256": sha(self.receipts / (module + ".json"))}, sort_keys=True), flush=True)
        ok = code == 0 and before == after and len(outs) == 6
        print(("PASS " if ok else "FAIL ") + module + " " + str(record["seconds"]) + "s", flush=True)
        if not ok:
            print(log.read_text(errors="replace")[-16000:], flush=True)
        return ok

    def audit(self):
        log = self.logs / (self.plan["audit"] + ".log")
        groups = {name: [] for name in ("AXIOMS", "ORIGIN", "SUMMARY")}
        for line in log.read_text().splitlines():
            for name in groups:
                marker = "NATIVE_STAGE_INDEX_TWO_" + name + " "
                if marker in line:
                    groups[name].append(json.loads(line.split(marker, 1)[1]))
        require(len(groups["SUMMARY"]) == 1, "Expected one exhaustive audit summary")
        summary = groups["SUMMARY"][0]
        owners = {row["module"]: row for row in groups["ORIGIN"]}
        declarations = groups["AXIOMS"]
        allowed = {"propext", "Classical.choice", "Quot.sound"}
        require(set(owners) == set(self.plan["implementation_roots"]) and len(groups["ORIGIN"]) == 4 and
                summary["origins"] == 4 and summary["required_public"] == 8 and
                len(declarations) == summary["declarations"] and
                len({row["name"] for row in declarations}) == len(declarations) and
                sum(row["private"] for row in declarations) == summary["private"] and
                sum(row["required_public"] for row in declarations) == 8 and
                set(summary["distinct_axioms"]) == allowed and
                all(set(row["axioms"]) <= allowed and row["module"] in owners for row in declarations),
                "Actual origin/public-head/standard-three audit transcript differs")
        for module, row in owners.items():
            group = [d for d in declarations if d["module"] == module]
            require(len(group) == row["declarations"] and sum(d["private"] for d in group) == row["private"] and
                    sum(d["required_public"] for d in group) == row["required_public"], "Audit per-origin totals differ")
        result = {"schema": "stage-index-two-ci-audit/v1", "summary": summary,
                  "origins": groups["ORIGIN"], "log": file_record(log),
                  "scope": "Unchanged pinned Audit.lean enforces seven theorem heads and one inductive result structure, every actual-origin private/generated declaration, and recursive standard-three axioms"}
        write_json(self.evidence / "audit.json", result)
        for declaration in declarations:
            print("STAGE_INDEX_TWO_AUDIT_ROW " + json.dumps(declaration, sort_keys=True), flush=True)
        for origin in groups["ORIGIN"]:
            print("STAGE_INDEX_TWO_AUDIT_ORIGIN " + json.dumps(origin, sort_keys=True), flush=True)
        print("STAGE_INDEX_TWO_AUDIT_SUMMARY " + json.dumps(summary, sort_keys=True), flush=True)
        return result

    def final_recheck(self):
        self.verify_sources()
        for module, node in self.nodes.items():
            require(sha(node["source"], force=True) == node["source_sha256"], "Closure source changed: " + module)
        external = read_json(self.evidence / "external-inputs.json")
        for module, row in external.items():
            for suffix, path in zip(PARTS, self.outputs(module)):
                require(sha(path, force=True) == row["outputs"][suffix]["sha256"], "External proof artifact changed")
        for name, row in read_json(self.evidence / "packages.json").items():
            self.clean_identity(self.packages / name, row["revision"])
            require(all(sha(path, force=True) == digest for path, digest in row["configuration_sha256"].items()),
                    "External package configuration changed")
        restoration = read_json(self.evidence / "restoration.json")
        inherited = set(restoration["modules"])
        cache_root = self.evidence / "cache" / restoration["checkpoint"]
        acceptance = read_json(cache_root / "acceptance.json")
        inventory = read_json(cache_root / "inventory.json")
        for module in sorted(inherited):
            q = read_json(cache_root / "raw-receipts" / (module + ".json"))
            mapped = {self.normalized_old_input(p, q["cwd"]): digest for p, digest in q["source_and_imports_after"].items()}
            normalized_digest = hashlib.sha256(json.dumps(mapped, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
            require(self.snapshot(module) == mapped and normalized_digest == acceptance["current_inputs"][module]["sha256"] and
                    len(mapped) == acceptance["current_inputs"][module]["entries"], "Inherited current inputs changed")
            require(sha(cache_root / "raw-receipts" / (module + ".json"), force=True) ==
                    inventory["files"]["build/receipts/" + module + ".json"]["sha256"] and
                    sha(cache_root / "raw-logs" / (module + ".log"), force=True) == q["log_sha256"],
                    "Original inherited receipt/log changed")
            for suffix, path in zip(PARTS, self.outputs(module)):
                expected = inventory["files"]["unit-vector-flows-lean/.lake/build/lib/lean/" + module.replace(".", "/") + suffix]
                require(sha(path, force=True) == expected["sha256"] and path.stat().st_size == expected["bytes"],
                        "Inherited output changed")
        fresh = {m for m in self.nodes if m.startswith("JainFirst.") or m in self.required} - inherited
        for module in sorted(fresh):
            self.fresh_current(module)
        require(self.required <= fresh and len(self.required) == 5 and
                fresh == self.required | set(self.plan["fresh_dependencies"]),
                "All five owned checks and exactly three dependencies must be fresh")
        audit = self.audit()
        write_json(self.evidence / "final-recheck.json", {"schema": "stage-index-two-ci-final-recheck/v1",
                    "all_checks_passed": True, "required_fresh": sorted(self.required),
                    "fresh_modules": sorted(fresh), "inherited_modules": sorted(inherited),
                    "external_modules": len(external), "finished_unix": time.time(),
                    "scope": "Producer-side exact checks; independent receiver acceptance remains required"})
        print("STAGE_INDEX_TWO_FINAL " + json.dumps({
            "proof_commit": PROOF, "compiler_sha256": COMPILER,
            "source_sha256": self.plan["source_sha256"],
            "configuration_sha256": self.plan["configuration_sha256"],
            "required_fresh": sorted(self.required), "fresh_dependencies": self.plan["fresh_dependencies"],
            "fresh_module_count": len(fresh), "inherited_module_count": len(inherited),
            "audit": audit["summary"], "independent_acceptance": "PENDING"}, sort_keys=True), flush=True)

    def build_all(self):
        self.load()
        self.verify_sources()
        require(not list(self.receipts.glob("*.json")), "Build phase requires all fresh receipts absent at start")
        restoration = read_json(self.evidence / "restoration.json")
        done = set(restoration["modules"])
        pending = {m for m in self.nodes if m.startswith("JainFirst.") or m in self.required} - done
        require(pending == self.required | set(self.plan["fresh_dependencies"]),
                "Build admission fresh scope differs from the reviewed eight-module set")
        failed, operational_error = [], None
        priority = set()
        def prioritize(module):
            if module in priority or module not in self.nodes:
                return
            priority.add(module)
            for dep in self.nodes[module]["imports"]:
                prioritize(dep)
        for module in (ROOT_PREFIX + "Index", ROOT_PREFIX + "Profiles"):
            prioritize(module)
        while pending:
            ready = sorted((m for m in pending if all(d not in self.nodes or
                            (not d.startswith("JainFirst.") and d not in self.required) or d in done
                            for d in self.nodes[m]["imports"])),
                           key=lambda m: (m not in self.required, m not in priority, m))
            if not ready:
                break
            module = ready[0]
            try:
                ok = self.compile_one(module)
            except BaseException as error:
                operational_error = {"module": module, "error": repr(error), "traceback": traceback.format_exc(),
                                     "scope": "Operational exception; no successful compiler result inferred"}
                write_json(self.evidence / "build-operational-error.json", operational_error)
                break
            pending.remove(module)
            if ok:
                done.add(module)
            else:
                failed.append(module)
            # A real source failure blocks only dependants. Other independent
            # owned branches continue, collecting their actual diagnostics.
            write_json(self.evidence / "build-progress.json", {"done": sorted(done), "failed": failed,
                        "pending": sorted(pending), "last_finished_unix": time.time()})
        complete = not pending and not failed and operational_error is None
        self.provenance()
        if complete:
            self.final_recheck()
        result = {"schema": "stage-index-two-ci-build-result/v1", "all_checks_passed": complete,
                  "failed_modules": failed, "blocked_or_unattempted": sorted(pending),
                  "operational_error": operational_error, "finished_unix": time.time(),
                  "required_fresh_passed": sorted(self.required & done),
                  "scope": "Raw receipts and independent verification determine acceptance, not this status label"}
        write_json(self.evidence / "build-result.json", result)
        return complete

    def export(self):
        """Export original bytes in separate bounded deterministic shards, also on failure."""
        identity_path = self.evidence / "identity.json"
        if identity_path.is_file():
            self.load(require_prepared=False)
        else:
            self.identity = {"proof_commit": PROOF, "ci": self.ci, "preparation_incomplete": True,
                             "script_sha256": sha(self.script), "plan_sha256": sha(self.plan_path)}
        provenance = self.provenance() if self.nodes else {"modules": {}}
        counts = dict(collections.Counter(row["kind"] for row in provenance["modules"].values()))
        result_path = self.evidence / "build-result.json"
        result = read_json(result_path) if result_path.is_file() else None
        producer_passed = bool(result and result.get("all_checks_passed") and
                               (self.evidence / "final-recheck.json").is_file())
        independent_path = self.evidence / "independent-verification.json"
        independent = read_json(independent_path) if independent_path.is_file() else None
        checker = self.plan["independent_verifier"]
        independent_passed = bool(independent and
            independent.get("status") == checker["required_report_status"] and
            independent.get("proof_commit") == PROOF and
            independent.get("independent_checker_sha256") == checker["sha256"] and
            independent.get("plan_sha256") == sha(self.plan_path) and
            identity_path.is_file() and independent.get("identity_sha256") == sha(identity_path) and
            set(independent.get("required_owned", [])) == self.required and
            set(independent.get("fresh_records", {})) == self.required | set(self.plan["fresh_dependencies"]) and
            independent.get("fresh_modules_checked") == 8 and
            independent.get("fresh_output_parts_checked") == 48 and
            independent.get("owned_output_parts_checked") == 30)
        passed = producer_passed and independent_passed
        required_passed = sorted(m for m in self.required if provenance["modules"].get(m, {}).get("kind") == "fresh")
        status = {"schema": "stage-index-two-ci-status/v1", "producer_all_checks_passed": producer_passed,
                  "independent_raw_checks_passed": independent_passed,
                  "independent_report": file_record(independent_path) if independent else None,
                  "validation_status": "RAW_CHECKS_PASS_EXTERNAL_REVIEW_PENDING" if passed else "INCOMPLETE_OR_FAILED",
                  "required_fresh_passed": required_passed, "required_fresh_total": 5,
                  "module_counts": counts, "run_identity": self.identity,
                  "independent_acceptance": "PENDING; labels are not acceptance evidence",
                  "build_result": result, "exported_unix": time.time()}
        destination = self.work / "export"
        destination.mkdir(exist_ok=True)
        require(not (destination / "index.json").exists(), "Refusing to overwrite an existing export")
        write_json(destination / "status.json", status)
        members = {}
        for root in (self.evidence, self.receipts, self.logs, self.build / "attempts"):
            if root.is_dir():
                for path in sorted(root.rglob("*")):
                    if path.is_file():
                        require(not path.is_symlink(), "Evidence must be an owned regular file")
                        members[str(path.relative_to(self.work))] = path
        console = self.work / "build-console.log"
        if console.is_file():
            members["build-console.log"] = console
        for module, row in provenance["modules"].items():
            if row["kind"] == "inherited":
                continue  # Its original pinned provider archive already retains those output bytes.
            for part in row["outputs"].values():
                require(part["member"] is not None, "Missing fresh/partial output export member")
                members[part["member"]] = Path(part["path"])
        limit = self.plan["shard_uncompressed_limit"]
        require(limit == 48 * 1024 ** 2, "Reviewed bounded shard size changed")
        batches, batch, payload = [], [], 0
        for name, path in sorted(members.items()):
            safe_relative(name)
            # PAX extended headers preserve long absolute-origin filenames in
            # member names; reserve a conservative 8 KiB per member overhead.
            size = path.stat().st_size
            cost = ((size + 511) // 512) * 512 + 8192
            require(cost + 10240 <= limit, "One metadata/output file exceeds bounded shard policy: " + name)
            if batch and payload + cost + 10240 > limit:
                batches.append(batch)
                batch, payload = [], 0
            batch.append((name, path))
            payload += cost
        if batch:
            batches.append(batch)
        require(len(batches) <= self.plan["maximum_export_shards"] == 32, "Export exceeds reviewed shard slots")
        shards = []
        for number, group in enumerate(batches, 1):
            filename = "shard-" + str(number).zfill(3) + ".tar.gz"
            archive = destination / filename
            require(shutil.disk_usage(self.work).free >= 256 * 1024 ** 2, "Export disk reserve unavailable")
            manifest = {}
            class CountingWriter:
                def __init__(self, stream):
                    self.stream, self.bytes = stream, 0
                def write(self, data):
                    self.bytes += len(data)
                    return self.stream.write(data)
                def flush(self):
                    return self.stream.flush()
            with archive.open("xb") as raw, gzip.GzipFile(filename="", mode="wb", fileobj=raw, mtime=0) as compressed:
                counted = CountingWriter(compressed)
                with tarfile.open(fileobj=counted, mode="w|", format=tarfile.PAX_FORMAT) as tar:
                    for name, path in group:
                        record = {"bytes": path.stat().st_size, "sha256": sha(path, force=True)}
                        info = tarfile.TarInfo(name)
                        info.size, info.mode, info.mtime, info.uid, info.gid = record["bytes"], 0o644, 0, 0, 0
                        info.uname = info.gname = ""
                        with path.open("rb") as source:
                            tar.addfile(info, source)
                        require(sha(path, force=True) == record["sha256"] and path.stat().st_size == record["bytes"],
                                "File changed during exact-byte export")
                        manifest[name] = record
                require(counted.bytes <= limit, "Actual uncompressed tar exceeds reviewed bound")
            shards.append({"filename": filename, "bytes": archive.stat().st_size, "sha256": sha(archive),
                           "uncompressed_tar_bytes": counted.bytes, "members": manifest})
        index = {"schema": "stage-index-two-ci-export/v1", "run_identity": self.identity,
                 "plan_sha256": sha(self.plan_path), "shards": shards, "status": status,
                 "scope": "Every fresh or partial output and original raw receipt/log is preserved. Inherited binary bytes remain in their pinned original provider checkpoint. Each shard is uploaded as a separate artifact."}
        write_json(destination / "index.json", index)
        print("EXPORTED " + str(len(shards)) + " bounded original-byte shards; independent acceptance pending", flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--phase", required=True, choices=("prepare", "build", "export"))
    parser.add_argument("--plan", required=True)
    parser.add_argument("--proof-root", required=True)
    parser.add_argument("--work-root", required=True)
    args = parser.parse_args()
    job = None
    try:
        job = Verification(args)
        if args.phase == "prepare":
            job.prepare()
        elif args.phase == "build":
            return 0 if job.build_all() else 1
        else:
            job.export()
        return 0
    except BaseException as error:
        detail = {"phase": args.phase, "error": repr(error), "traceback": traceback.format_exc(),
                  "unix_time": time.time(), "all_checks_passed": False,
                  "scope": "An exception is not a successful compiler result. Earlier raw successes/failures are preserved."}
        if job is not None:
            try:
                write_json(job.evidence / ("phase-error-" + args.phase + ".json"), detail)
            except OSError:
                pass
        print(json.dumps(detail, indent=2), file=sys.stderr, flush=True)
        return 1


if __name__ == "__main__":
    sys.exit(main())



