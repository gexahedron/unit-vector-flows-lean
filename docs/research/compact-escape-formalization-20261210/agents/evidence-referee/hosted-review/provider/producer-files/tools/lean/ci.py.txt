#!/usr/bin/env python3
"""Incremental Lean builds and portable checkpoints. Python 3.11+, Lake 4.36.

Cache transport and compiler receipts are not mathematical/action acceptance.
The existing exhaustive audits and independent evidence reviews still apply.
"""
from __future__ import annotations

import argparse
import contextlib
import errno
import fcntl
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import platform
import re
import signal
import shutil
import subprocess
import sys
import tarfile
import tempfile
import time

SCHEMA = "jain-lean-checkpoint-v1"
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
MODULE = re.compile(r"JainFirst(?:\.[A-Za-z_][A-Za-z_0-9']*)*")
HERE = Path(__file__).resolve()


def digest(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def write_json(path: Path, value) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)


def output(args, repo: Path, env=None) -> str:
    return subprocess.check_output(args, cwd=repo, env=env, text=True).strip()


def identity(repo: Path) -> dict:
    """Source commits intentionally do not partition an incremental cache."""
    prefix = Path(output(["lean", "--print-prefix"], repo))
    compiler = prefix / "bin" / ("lean.exe" if os.name == "nt" else "lean")
    return {
        "schema": SCHEMA,
        "platform": platform.system(),
        "architecture": platform.machine(),
        "compiler_version": output(["lean", "--version"], repo),
        "compiler_sha256": digest(compiler),
        "lake_version": output(["lake", "--version"], repo),
        "configuration": {p: digest(repo / p) for p in CONFIGS if (repo / p).is_file()},
    }


def abi_key(value: dict) -> str:
    return hashlib.sha256(json.dumps(value, sort_keys=True).encode()).hexdigest()[:32]


def cache_root(state: Path) -> Path:
    return Path(os.environ.get("JAIN_LEAN_CACHE", state / "cache")).resolve()


def checkpoint_destination(state: Path, name: str) -> Path:
    parts = PurePosixPath(name).parts
    return cache_root(state).joinpath(*parts[1:]) if parts[0] == "cache" else state / name


def module_source(repo: Path, module: str) -> Path:
    if not MODULE.fullmatch(module):
        raise ValueError(f"Not a project module: {module!r}")
    path = repo.joinpath(*module.split(".")).with_suffix(".lean")
    if not path.is_file():
        raise ValueError(f"Missing module source: {module}")
    return path


def plan(repo: Path, base=None, roots=(), contribution=None, all_modules=False) -> dict:
    changed, comparison_base = [], None
    if base:
        # Incoming main changes are not topic deletions. Compare our common
        # ancestor with the worktree so topic commits and local edits are covered.
        comparison_base = output(["git", "merge-base", base, "HEAD"], repo)
        changed = output(["git", "diff", "--no-renames", "--name-only", comparison_base, "--"], repo).splitlines()
    audits, action = [], None
    requested = list(roots)
    if contribution:
        spec = json.loads(Path(contribution).read_text())
        action, audits = spec["action"], spec["audits"]
        if not isinstance(action, str) or not action.strip():
            raise ValueError("A contribution must name one action")
        if not isinstance(spec["roots"], list) or not isinstance(audits, list) or not audits:
            raise ValueError("A contribution needs roots and explicit exhaustive-audit modules")
        requested.extend(spec["roots"])
        requested.extend(audits)
    for path in changed:
        if path in CONFIGS or path == "JainFirst.lean":
            all_modules = True
        elif path.startswith("JainFirst/") and path.endswith(".lean"):
            if (repo / path).is_file():
                requested.append(path[:-5].replace("/", "."))
            else:
                # Deleting/renaming an import can break an otherwise unchanged consumer.
                all_modules = True
    if all_modules:
        # The umbrella intentionally omits additive and historical modules. A
        # configuration change or deleted import must also check their unchanged
        # consumers, not merely the umbrella's existing dependency closure.
        tracked = output(["git", "ls-files", "-z", "--", "JainFirst.lean", "JainFirst"], repo).split("\0")
        requested = ["JainFirst"] + requested
        requested.extend(path[:-5].replace("/", ".") for path in tracked
                         if path.endswith(".lean") and (repo / path).is_file()
                         and MODULE.fullmatch(path[:-5].replace("/", ".")))
    if any(not isinstance(m, str) for m in requested):
        raise ValueError("Module names must be strings")
    requested = sorted(set(requested))
    for m in requested:
        module_source(repo, m)
    if not requested and not base:
        raise ValueError("Supply --base, --module, --contribution, or explicit --all")
    return {
        "schema": SCHEMA, "action": action, "base": base,
        "comparison_base": comparison_base,
        "source_commit": output(["git", "rev-parse", "HEAD"], repo),
        "roots": requested, "audits": audits, "whole_project": all_modules,
        "source_sha256": {m: digest(module_source(repo, m)) for m in requested},
        "changed_paths": changed,
    }


def check_sources(repo: Path, value: dict) -> None:
    if value.get("schema") != SCHEMA:
        raise ValueError("Unsupported plan schema")
    actual = {m: digest(module_source(repo, m)) for m in value["roots"]}
    if actual != value["source_sha256"]:
        raise ValueError("Sources changed since planning; generate a new plan")


def run_logged(command, repo: Path, env: dict, log: Path) -> int:
    log.parent.mkdir(parents=True, exist_ok=True)
    print("+ " + " ".join(map(str, command)), flush=True)
    with log.open("w") as f:
        process = subprocess.Popen(command, cwd=repo, env=env, stdout=subprocess.PIPE,
                                   stderr=subprocess.STDOUT, text=True, start_new_session=True)
        try:
            for line in process.stdout:
                f.write(line)
                f.flush()
                print(line, end="", flush=True)
            return process.wait()
        except BaseException:
            with contextlib.suppress(ProcessLookupError):
                os.killpg(process.pid, signal.SIGTERM)
            try:
                process.wait(timeout=5)
            except subprocess.TimeoutExpired:
                with contextlib.suppress(ProcessLookupError):
                    os.killpg(process.pid, signal.SIGKILL)
                process.wait()
            raise


@contextlib.contextmanager
def fresh_project_namespace(repo: Path, run: Path, roots):
    """Borrow dependencies into a private namespace; exclude every owned output.

    Lean resolves a top-level namespace in the first matching LEAN_PATH entry.
    An empty JainFirst directory would therefore hide unchanged dependencies.
    Hard links avoid copying the dependency closure; owned basename.* files are
    never linked, so compiling an owned module cannot overwrite cached bytes.
    """
    built = repo / ".lake/build/lib/lean"
    candidates = sorted([*(built / "JainFirst").rglob("*"), *built.glob("JainFirst.*")])
    if not any(p.is_file() for p in candidates):
        raise ValueError("Current Lake build has no JainFirst namespace")
    fresh = run / "strict"
    fresh.mkdir(parents=True, exist_ok=False)
    owned = [Path(*m.split(".")) for m in roots]
    borrowed = {}
    created = []
    try:
        for source in candidates:
            if not source.is_file():
                continue
            relative = source.relative_to(built)
            if any(relative.parent == stem.parent and relative.name.startswith(stem.name + ".")
                   for stem in owned):
                continue
            target = fresh / relative
            target.parent.mkdir(parents=True, exist_ok=True)
            created.append(target)
            try:
                os.link(source.resolve(), target)
            except OSError as error:
                if error.errno != errno.EXDEV:
                    raise
                shutil.copy2(source, target)
            borrowed[str(target)] = {"source": str(source), "sha256": digest(target)}
        for stem in owned:
            if any((fresh / stem.parent).glob(stem.name + ".*")):
                raise ValueError(f"Cached owned output leaked into fresh namespace: {stem}")
        yield borrowed
    finally:
        # Keep fresh owned outputs and their receipts; do not duplicate borrowed
        # dependencies in checkpoints or retain links to mutable external files.
        for target in created:
            target.unlink(missing_ok=True)


def dependency_artifacts(repo: Path, dependencies) -> dict:
    """Include private/server/IR companions used alongside imported .olean files."""
    paths = set()
    for name in dependencies:
        path = Path(name)
        if not path.is_absolute():
            path = repo / path
        paths.add(path)
        if path.suffix == ".olean":
            paths.update(path.parent.glob(path.stem + ".*"))
    return {str(p): digest(p) for p in sorted(paths) if p.is_file()}


def strict_check(repo: Path, state: Path, plan_path: Path, run: Path, memory: int) -> int:
    """Invoked inside 'lake env'; fresh outputs never overwrite cached artifacts."""
    value = json.loads(plan_path.read_text())
    check_sources(repo, value)
    with fresh_project_namespace(repo, run, value["roots"]) as borrowed:
        provenance = {"owned_roots": value["roots"], "borrowed": borrowed,
                      "inputs_stable": None, "acceptance": "dependency-progress-only"}
        write_json(run / "strict-inherited.json", provenance)
        code = _strict_check_seeded(repo, state, plan_path, run, memory)
        stable = all(Path(v["source"]).is_file() and digest(Path(v["source"])) == v["sha256"]
                     and Path(p).is_file() and digest(Path(p)) == v["sha256"]
                     for p, v in borrowed.items())
        provenance["inputs_stable"] = stable
        write_json(run / "strict-inherited.json", provenance)
        return code if stable else 1


def _strict_check_seeded(repo: Path, state: Path, plan_path: Path, run: Path, memory: int) -> int:
    value = json.loads(plan_path.read_text())
    check_sources(repo, value)
    compiler = os.environ.get("JAIN_REAL_LEAN") or shutil.which("lean")
    if not compiler:
        raise ValueError("Lean is absent from Lake's environment")
    compiler_hash = digest(Path(compiler).resolve())
    env = os.environ.copy()
    fresh = run / "strict"
    fresh.mkdir(parents=True, exist_ok=True)
    env["LEAN_PATH"] = str(fresh) + os.pathsep + env.get("LEAN_PATH", "")
    sources = {module_source(repo, m).resolve(): m for m in value["roots"]}
    edges = {}
    for source, m in sources.items():
        deps = output([compiler, "--src-deps", str(source)], repo, env).splitlines()
        edges[m] = [sources[Path(d).resolve()] for d in deps if Path(d).resolve() in sources]
    ordered, visiting = [], set()

    def visit(m):
        if m in visiting:
            raise ValueError("Cyclic owned-module imports")
        if m in ordered:
            return
        visiting.add(m)
        for d in edges[m]:
            visit(d)
        visiting.remove(m)
        ordered.append(m)

    for m in value["roots"]:
        visit(m)
    passed, records = set(), []
    for m in ordered:
        if any(d not in passed for d in edges[m]):
            record = {"module": m, "status": "blocked-by-failed-owned-import"}
        else:
            source = module_source(repo, m)
            destination = fresh.joinpath(*m.split("."))
            destination.parent.mkdir(parents=True, exist_ok=True)
            command = [compiler, "-DwarningAsError=true", "-j1", f"-M{memory}",
                       "-o", str(destination.with_suffix(".olean")),
                       "-i", str(destination.with_suffix(".ilean")), str(source)]
            dependencies = output([compiler, "--deps", str(source)], repo, env).splitlines()
            inputs = dependency_artifacts(repo, dependencies)
            started = time.time()
            log = run / "logs" / (m + ".log")
            # Share the same admission budget with other checkouts' Lake workers.
            invocation = [env["LEAN"], *command[1:]]
            code = run_logged(invocation, repo, env, log)
            stable = dependency_artifacts(repo, dependencies) == inputs
            stable = stable and digest(source) == value["source_sha256"][m]
            record = {
                "module": m, "status": "passed" if code == 0 and stable else "failed",
                "exit_code": code, "command": invocation, "compiler_command": command,
                "compiler_sha256": compiler_hash,
                "source_sha256": value["source_sha256"][m], "imports_sha256": inputs,
                "inputs_stable": stable, "started_unix": started,
                "elapsed_seconds": time.time() - started, "log_sha256": digest(log),
                "outputs_sha256": {str(p.relative_to(run)): digest(p)
                    for p in destination.parent.glob(destination.name + ".*") if p.is_file()},
            }
            if record["status"] == "passed":
                passed.add(m)
        records.append(record)
        write_json(run / "strict-results.json", {"records": records, "audits": value["audits"],
                   "acceptance": "compiler-results-only-independent-audit-review-required"})
    check_sources(repo, value)
    return 0 if len(passed) == len(value["roots"]) else 1


def build(repo: Path, state: Path, plan_path: Path, fresh: bool, memory: int, jobs: int) -> int:
    value = json.loads(plan_path.read_text())
    check_sources(repo, value)
    if fresh and not value["audits"]:
        raise ValueError("--fresh requires a contribution with explicit audit roots")
    current = identity(repo)
    cache = cache_root(state) / abi_key(current)
    cache.mkdir(parents=True, exist_ok=True)
    run = state / "runs" / f"{time.time_ns()}"
    run.mkdir(parents=True)
    env = os.environ.copy()
    env.update(LAKE_ARTIFACT_CACHE="true", LAKE_RESTORE_ARTIFACTS="true",
               LAKE_CACHE_DIR=str(cache))
    # Lake may start many dependency processes. Gate those processes across
    # workspaces sharing this cache, while leaving its incremental scheduler intact.
    prefix = Path(output(["lean", "--print-prefix"], repo))
    # Lake resolves LEAN back to <sysroot>/bin/lean. Give it a private view of
    # the official installation, with only that executable replaced by our gate.
    # All other files are read through links; the official toolchain is untouched.
    overlay = state / "toolchains" / abi_key(current)
    (overlay / "bin").mkdir(parents=True, exist_ok=True)
    for p in prefix.iterdir():
        if p.name != "bin" and not (overlay / p.name).exists():
            (overlay / p.name).symlink_to(p, target_is_directory=p.is_dir())
    for p in (prefix / "bin").iterdir():
        if p.name != "lean" and not (overlay / "bin" / p.name).exists():
            (overlay / "bin" / p.name).symlink_to(p)
    gate = overlay / "bin" / "lean"
    shutil.copyfile(HERE.with_name("lean_gate.py"), gate)
    gate.chmod(0o755)
    env.update(LEAN=str(gate), LEAN_SYSROOT=str(overlay), LAKE_OVERRIDE_LEAN="true",
               JAIN_REAL_LEAN=str(prefix / "bin" / "lean"),
               JAIN_LEAN_SLOTS=str(cache / "worker-slots"),
               JAIN_LEAN_JOBS=str(jobs), JAIN_LEAN_MEMORY_MIB=str(memory))
    summary = {"schema": SCHEMA, "identity": current, "plan": value,
               "started_unix": time.time(), "status": "running",
               "acceptance": "none"}
    write_json(run / "plan.json", value)
    write_json(run / "summary.json", summary)
    code = 1
    try:
        if not value["roots"]:
            code = 0
        else:
            # Lake supplies dependency tracing/content addressing. Do not implement
            # a second incompatible import/recipe cache or use lake --old.
            command = ["lake", "--no-ansi", "--wfail", "build"] + [f"+{m}:olean" for m in value["roots"]]
            code = run_logged(command, repo, env, run / "logs" / "incremental.log")
            if code == 0 and fresh:
                command = ["lake", "env", sys.executable, str(HERE), "--repo", str(repo),
                           "--state", str(state), "_strict", "--plan", str(run / "plan.json"),
                           "--run", str(run), "--memory-mib", str(memory)]
                code = run_logged(command, repo, env, run / "logs" / "fresh-driver.log")
        check_sources(repo, value)
        if identity(repo) != current:
            raise ValueError("Compiler/configuration changed during build")
        summary["status"] = ("strict-roots-passed-review-required" if fresh else
                             "incremental-build-passed") if code == 0 else "failed"
        return code
    finally:
        if summary["status"] == "running":
            summary["status"] = "interrupted-or-invalidated"
        summary.update(finished_unix=time.time(), elapsed_seconds=time.time()-summary["started_unix"],
                       exit_code=code)
        write_json(run / "summary.json", summary)
        write_json(state / "latest.json", {"run": str(run), "status": summary["status"]})


def pack(repo: Path, state: Path, archive: Path) -> None:
    current = identity(repo)
    files = {}
    runs = state / "runs"
    latest = sorted(p for p in runs.iterdir() if p.is_dir())[-1:] if runs.exists() else []
    for parent in [cache_root(state) / abi_key(current), *latest]:
        if not parent.exists():
            continue
        strict_owned = None
        for p in sorted(parent.rglob("*")):
            if p.is_symlink():
                raise ValueError(f"Checkpoint contains a symlink: {p}")
            if p.is_file():
                if parent in latest and p.relative_to(parent).parts[0] == "strict":
                    # A killed strict worker may not reach its finally cleanup.
                    # Only the run's planned owned outputs belong in the packet;
                    # inherited dependencies are already in the incremental cache.
                    if strict_owned is None:
                        run_plan = json.loads((parent / "plan.json").read_text())
                        roots = run_plan.get("roots")
                        if (run_plan.get("schema") != SCHEMA or not isinstance(roots, list)
                                or any(not isinstance(m, str) or not MODULE.fullmatch(m) for m in roots)):
                            raise ValueError("Invalid strict-output ownership plan")
                        strict_owned = [Path(*m.split(".")) for m in roots]
                    relative = p.relative_to(parent / "strict")
                    if not any(relative.parent == stem.parent and relative.name.startswith(stem.name + ".")
                               for stem in strict_owned):
                        continue
                name = (Path("cache") / p.relative_to(cache_root(state))).as_posix() \
                    if parent not in latest else p.relative_to(state).as_posix()
                files[name] = digest(p)
    metadata = {"schema": SCHEMA, "identity": current, "files_sha256": files,
                "created_unix": time.time(), "acceptance": "cache-and-progress-only",
                "source_commit": output(["git", "rev-parse", "HEAD"], repo),
                "producer": {k: os.environ.get(k) for k in (
                    "GITHUB_REPOSITORY", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT",
                    "GITHUB_WORKFLOW_SHA", "GITHUB_EVENT_NAME", "GITHUB_SHA")}}
    archive.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(dir=state) as directory:
        marker = Path(directory) / "checkpoint.json"
        write_json(marker, metadata)
        pending = archive.with_suffix(archive.suffix + ".tmp")
        with tarfile.open(pending, "w:gz", compresslevel=1, dereference=True) as tar:
            tar.add(marker, arcname="checkpoint.json")
            for name in files:
                source = checkpoint_destination(state, name)
                tar.add(source, arcname=name, recursive=False)
                if digest(source) != files[name]:
                    raise ValueError(f"Cache/progress changed during checkpoint: {name}")
        pending.replace(archive)
    print(json.dumps({"archive": str(archive), "sha256": digest(archive),
                      "bytes": archive.stat().st_size, "files": len(files)}))


def restore(repo: Path, state: Path, archive: Path, expected_sha=None) -> None:
    if expected_sha and digest(archive) != expected_sha:
        raise ValueError("Checkpoint archive checksum mismatch")
    current = identity(repo)
    with tarfile.open(archive, "r:gz") as tar:
        members = tar.getmembers()
        names = [m.name for m in members]
        if len(set(names)) != len(names):
            raise ValueError("Duplicate archive members")
        if sum(m.size for m in members) > 64 * 1024**3:
            raise ValueError("Checkpoint exceeds the 64 GiB unpacked limit")
        marker_info = tar.getmember("checkpoint.json")
        if not marker_info.isfile() or marker_info.size > 64 * 1024**2:
            raise ValueError("Invalid checkpoint metadata")
        marker = tar.extractfile("checkpoint.json")
        metadata = json.load(marker)
        if metadata["schema"] != SCHEMA or metadata["identity"] != current:
            raise ValueError("Checkpoint toolchain/platform/configuration mismatch")
        expected = metadata["files_sha256"]
        if not isinstance(expected, dict) or "checkpoint.json" in expected:
            raise ValueError("Invalid checkpoint file inventory")
        if set(names) != set(expected) | {"checkpoint.json"}:
            raise ValueError("Archive inventory mismatch")
        allowed_cache = f"cache/{abi_key(current)}/"
        # Authenticate the whole archive before modifying the cache. Never unpack
        # source files, hooks, paths outside state, links, or executable metadata.
        with tempfile.TemporaryDirectory(dir=state) as directory:
            stage = Path(directory)
            for m in members:
                name = PurePosixPath(m.name)
                if (not m.isfile() or name.is_absolute() or ".." in name.parts or
                        name.as_posix() != m.name or "\\" in m.name or not (m.name == "checkpoint.json" or
                        m.name.startswith(allowed_cache) or m.name.startswith("runs/"))):
                    raise ValueError(f"Disallowed archive member: {m.name}")
                if m.name == "checkpoint.json":
                    continue
                p = stage.joinpath(*name.parts)
                p.parent.mkdir(parents=True, exist_ok=True)
                # Exclusive creation also rejects filesystem-specific aliases,
                # before any authenticated cache/progress destination is changed.
                with tar.extractfile(m) as source, p.open("xb") as target:
                    shutil.copyfileobj(source, target)
                if digest(p) != expected[m.name]:
                    raise ValueError(f"Checkpoint member checksum mismatch: {m.name}")
                destination = checkpoint_destination(state, m.name)
                if destination.is_symlink() or any(q.is_symlink() for q in destination.parents
                                                   if q != state.parent):
                    raise ValueError("Restore destination contains a symlink")
                if destination.exists() and digest(destination) != expected[m.name]:
                    raise ValueError(f"Conflicting existing checkpoint file: {m.name}")
            for name in expected:
                destination = checkpoint_destination(state, name)
                destination.parent.mkdir(parents=True, exist_ok=True)
                if not destination.exists():
                    (stage / name).replace(destination)
    print(f"Restored {len(expected)} cache/progress files; proof acceptance remains separate.")


def fetch(repo: Path, state: Path, repository: str, run_id: int, allow_pr: bool, attempt=None) -> None:
    if not re.fullmatch(r"[A-Za-z0-9_.-]+/[A-Za-z0-9_.-]+", repository):
        raise ValueError("Invalid GitHub repository")
    data = json.loads(output(["gh", "api", f"repos/{repository}/actions/runs/{run_id}"], repo))
    if data["head_repository"]["full_name"] != repository:
        raise ValueError("Checkpoint run belongs to another source repository")
    if data["path"] != ".github/workflows/lean-ci.yml":
        raise ValueError("Unexpected checkpoint producer workflow")
    if not allow_pr and (data["head_branch"] != "main" or
                         data["event"] not in ("push", "workflow_dispatch")):
        raise ValueError("Use a main producer, or explicitly opt in with --allow-pr")
    attempt = attempt or data["run_attempt"]
    if not isinstance(attempt, int) or not 1 <= attempt <= data["run_attempt"]:
        raise ValueError("Invalid workflow attempt")
    with tempfile.TemporaryDirectory(dir=state) as directory:
        subprocess.run(["gh", "run", "download", str(run_id), "--repo", repository,
                        "--name", f"lean-checkpoint-{attempt}", "--dir", directory], cwd=repo, check=True)
        archive = Path(directory) / "checkpoint.tar.gz"
        checksum = (Path(directory) / "checkpoint.sha256").read_text().split()[0]
        restore(repo, state, archive, checksum)


def main(argv=None) -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--state", type=Path)
    parser.add_argument("--cache-dir", type=Path, help="Shared cache; reports remain per workspace")
    sub = parser.add_subparsers(dest="command", required=True)
    sub.add_parser("key")
    p = sub.add_parser("plan")
    p.add_argument("--base")
    p.add_argument("--module", action="append", default=[])
    p.add_argument("--contribution", type=Path)
    p.add_argument("--all", action="store_true")
    p.add_argument("--output", type=Path)
    p = sub.add_parser("build")
    p.add_argument("--plan", type=Path, required=True)
    p.add_argument("--fresh", action="store_true")
    p.add_argument("--memory-mib", type=int, default=10000)
    p.add_argument("--jobs", type=int, default=1, help="Concurrent Lean processes sharing the cache")
    p = sub.add_parser("_strict")
    p.add_argument("--plan", type=Path, required=True)
    p.add_argument("--run", type=Path, required=True)
    p.add_argument("--memory-mib", type=int, required=True)
    p = sub.add_parser("pack")
    p.add_argument("archive", type=Path)
    p = sub.add_parser("restore")
    p.add_argument("archive", type=Path)
    p.add_argument("--sha256")
    p = sub.add_parser("fetch")
    p.add_argument("--repository", default="gexahedron/unit-vector-flows-lean")
    p.add_argument("--run", type=int, required=True)
    p.add_argument("--allow-pr", action="store_true")
    p.add_argument("--attempt", type=int, help="Defaults to the run's latest attempt")
    args = parser.parse_args(argv)
    repo = args.repo.resolve()
    state = (args.state or repo / ".lean-ci").resolve()
    state.mkdir(parents=True, exist_ok=True)
    if args.cache_dir:
        os.environ["JAIN_LEAN_CACHE"] = str(args.cache_dir.resolve())
    with (state / "lock").open("a") as lock:
        # The strict child executes while its parent already holds this lock.
        if args.command != "_strict":
            fcntl.flock(lock, fcntl.LOCK_EX)
        if args.command == "key":
            print(abi_key(identity(repo)))
        elif args.command == "plan":
            value = plan(repo, args.base, args.module, args.contribution, args.all)
            write_json(args.output or state / "plan.json", value)
            print(json.dumps(value, indent=2))
        elif args.command == "build":
            if args.memory_mib <= 0 or args.jobs <= 0:
                raise ValueError("Memory and worker limits must be positive")
            return build(repo, state, args.plan.resolve(), args.fresh, args.memory_mib, args.jobs)
        elif args.command == "_strict":
            return strict_check(repo, state, args.plan, args.run, args.memory_mib)
        elif args.command == "pack":
            pack(repo, state, args.archive.resolve())
        elif args.command == "restore":
            restore(repo, state, args.archive.resolve(), args.sha256)
        elif args.command == "fetch":
            fetch(repo, state, args.repository, args.run, args.allow_pr, args.attempt)
    return 0


def terminate_cli(signum, _frame):
    # Let run_logged clean up its child process group and build write failure
    # progress, including when a fresh-check driver owns another compiler group.
    raise SystemExit(128 + signum)


if __name__ == "__main__":
    signal.signal(signal.SIGTERM, terminate_cli)
    try:
        sys.exit(main())
    except (ValueError, KeyError, OSError, tarfile.TarError, subprocess.CalledProcessError) as error:
        print(f"lean-ci: {error}", file=sys.stderr)
        sys.exit(1)
