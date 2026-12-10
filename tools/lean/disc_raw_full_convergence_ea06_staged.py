#!/usr/bin/env python3
"""Stage the raw-disc contribution through the unchanged common proof gate.

This is a new controller, not a change to the frozen hosted helper or common
controllers. Every early packet is progress only. The final mathematical gate
is still one invocation of the common _strict on all ten explicit implementation/audit roots.
"""
from __future__ import annotations

import argparse
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import shlex
import shutil
import signal
import subprocess
import sys
import tarfile
import threading
import time
import traceback

HELPER = 'tools/lean/disc_raw_full_convergence_ea06_staged.py'
WORKFLOW = '.github/workflows/disc-raw-full-convergence-ea06.yml'
BASE_HELPER = 'tools/lean/disc_raw_full_convergence_ea06_hosted.py'
BASE_WORKFLOW = '.github/workflows/disc-raw-full-convergence-ea06.yml'
BASE_SHA = '8def5609d054254ab3343083ad561b9e2c622bf70a220ffcce40236abb5ea8bd'
BASE_WORKFLOW_SHA = '9f0c4f752f954afd928ca2efe36362df3ff826c9cde717e78db7a58e12f485c8'
MEMORY_MIB = 10000
JOBS = 1
PHASES = ("admit", "hydrate", "prerequisite", "strict")
LABELS = ("setup", "admitted", "hydrated", *("prerequisite-" + str(i) for i in range(1, 85)), "final")


def sha(path: Path) -> str:
    h = hashlib.sha256()
    with path.open("rb") as f:
        for block in iter(lambda: f.read(1024 * 1024), b""):
            h.update(block)
    return h.hexdigest()


def encoded(value) -> bytes:
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def once(path: Path, value) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    with path.open("xb") as f:
        f.write(encoded(value))


def update(path: Path, value) -> None:
    path.parent.mkdir(parents=True, exist_ok=True)
    tmp = path.with_name(path.name + ".new")
    with tmp.open("xb") as f:
        f.write(encoded(value))
    os.replace(tmp, path)


def read(path: Path):
    return json.loads(path.read_text())


def load_base():
    controller = Path(__file__).resolve().parents[2]
    for name, digest in ((BASE_HELPER, BASE_SHA), (BASE_WORKFLOW, BASE_WORKFLOW_SHA)):
        path = controller / name
        if path.is_symlink() or not path.is_file() or sha(path) != digest:
            raise ValueError("Frozen controller library differs: " + name)
    spec = importlib.util.spec_from_file_location("ea06_frozen_hosted", controller / BASE_HELPER)
    module = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(module)
    return module


def controller_files(base):
    controller = Path(__file__).resolve().parents[2]
    head = base.get(["git", "rev-parse", "HEAD"], controller)
    if head != os.environ.get("GITHUB_SHA"):
        raise ValueError("Staged controller is not the event's immutable checkout")
    if base.get(["git", "status", "--porcelain", "--untracked-files=all"], controller):
        raise ValueError("Staged controller checkout is dirty")
    if os.environ.get("GITHUB_WORKFLOW_SHA") != head:
        raise ValueError("Staged workflow revision differs from controller")
    expected_ref = base.REPOSITORY + "/" + WORKFLOW + "@refs/heads/" + base.BRANCH
    if os.environ.get("GITHUB_WORKFLOW_REF") != expected_ref:
        raise ValueError("Unexpected staged workflow identity")
    result = {}
    for name in sorted({BASE_HELPER, BASE_WORKFLOW, HELPER, WORKFLOW, base.NATIVE_RETRY_SCOPE}):
        path = controller / name
        if path.is_symlink() or not path.is_file():
            raise ValueError("Missing regular controller file: " + name)
        committed = subprocess.check_output(["git", "show", head + ":" + name], cwd=controller)
        if hashlib.sha256(committed).hexdigest() != sha(path):
            raise ValueError("Staged controller bytes changed: " + name)
        result[name] = sha(path)
    return result


def resources(repo):
    memory = {}
    path = Path("/proc/meminfo")
    if path.is_file():
        for line in path.read_text().splitlines():
            key, value = line.split(":", 1)
            if key in {"MemTotal", "MemAvailable", "SwapTotal", "SwapFree"}:
                memory[key] = value.strip()
    disk = shutil.disk_usage(repo)
    return {"memory": memory, "disk_free_bytes": disk.free,
            "lean_jobs": JOBS, "lean_memory_mib": MEMORY_MIB}


def notice(message):
    # Messages contain only fixed phase names and the original module allowlist.
    clean = message.replace("%", "%25").replace("\r", "%0D").replace("\n", "%0A")
    print("::notice title=ea06 validation progress::" + clean, flush=True)


def captured(command, repo, env, log, label, relay=False):
    """Keep complete output on disk; console output is bounded observation only."""
    log.parent.mkdir(parents=True, exist_ok=True)
    notice("process starting: " + label)
    started, tick, pending = time.monotonic(), 0.0, b""
    discard = False
    process = None
    with log.open("xb") as output:
        output.write(("+ " + shlex.join(command) + "\n").encode())
        output.flush()
        try:
            process = subprocess.Popen(command, cwd=repo, env=env, stdout=output,
                stderr=subprocess.STDOUT, start_new_session=True)
            with log.open("rb") as observed:
                while True:
                    chunk = observed.read(65536)
                    if relay and chunk:
                        # Only our fixed notices/heartbeats are relayed, never compiler output.
                        for part in chunk.splitlines(keepends=True):
                            ended = part.endswith(b"\n")
                            if not discard:
                                pending += part
                                if len(pending) > 8192:
                                    discard, pending = True, b""
                            if ended:
                                if not discard and pending.startswith((
                                        b"::notice title=ea06 validation progress::",
                                        b"ea06 strict heartbeat ", b"ea06 dependency graph progress ")):
                                    print(pending.decode("utf-8", errors="replace").rstrip(), flush=True)
                                pending, discard = b"", False
                    if process.poll() is not None and not chunk:
                        break
                    if time.monotonic() - tick >= 30:
                        print("ea06 process heartbeat " + json.dumps({"phase": label,
                            "elapsed_seconds": round(time.monotonic() - started, 1),
                            "resources": resources(repo)}), flush=True)
                        tick = time.monotonic()
                    if not chunk:
                        time.sleep(1)
            code = process.wait()
        finally:
            if process is not None and process.poll() is None:
                os.killpg(process.pid, signal.SIGTERM)
                try:
                    process.wait(timeout=5)
                except subprocess.TimeoutExpired:
                    os.killpg(process.pid, signal.SIGKILL)
                    process.wait()
    notice("process exited: " + label + "; exit " + str(code))
    return code


def run_path(base, repo):
    return repo / ".lean-ci/runs" / ("disc-raw-full-convergence-ea06-" + base.PROOF)


def stage_environment():
    return {name: os.environ.get(name) for name in (
        "LAKE_ARTIFACT_CACHE", "LAKE_RESTORE_ARTIFACTS", "LAKE_CACHE_DIR",
        "LEAN", "LEAN_SYSROOT", "LEAN_PATH", "LAKE_OVERRIDE_LEAN", "JAIN_REAL_LEAN",
        "JAIN_LEAN_SLOTS", "JAIN_LEAN_JOBS", "JAIN_LEAN_MEMORY_MIB",
        "JAIN_RAWDISC_RUNTIME_ROOT", "JAIN_RAWDISC_RUNTIME_QUAL_SHA256")}


def check_binding(base, repo, out):
    binding = read(out / "staged-binding.json")
    if (binding["proof_commit"] != base.PROOF or binding["controller_files"] != controller_files(base)
            or binding["run_id"] != os.environ.get("GITHUB_RUN_ID")
            or binding["run_attempt"] != os.environ.get("GITHUB_RUN_ATTEMPT")
            or binding["repo"] != str(repo) or binding["output"] != str(out)
            or binding["memory_mib"] != MEMORY_MIB or binding["jobs"] != JOBS
            or binding["stage_environment"] != stage_environment()
            or binding["owned_roots"] != base.OWNED or binding["prerequisites"] != base.EXTRA
            or binding["runtime_qualification_sha256"] != sha(out / "runtime-qualification.json")
            or binding["source_graph_sha256"] != sha(out / "source-graph.json")
            or binding["donor_source_equality_sha256"] != sha(out / "donor-source-equality.json")
            or binding["native_retry_scope_sha256"] != sha(out / "native-retry-scope.json")
            or binding["plan_sha256"] != sha(run_path(base, repo) / "plan.json")):
        raise ValueError("Staged admission binding changed")
    base.source_pin(repo)
    graph = read(out / "source-graph.json")
    base.check_sources(repo, graph["modules"])
    return graph


def prerequisite_order(base, graph):
    ordered, visiting = [], set()
    def visit(module):
        if module in visiting:
            raise ValueError("Cyclic prerequisite graph")
        if module in ordered:
            return
        visiting.add(module)
        for dependency in graph[module]["project_imports"]:
            if dependency in base.OWNED:
                raise ValueError("Prerequisite depends on an owned proof")
            if dependency in base.EXTRA:
                visit(dependency)
        visiting.remove(module)
        ordered.append(module)
    for module in base.EXTRA:
        visit(module)
    return ordered


def required_graph(base, repo, out, compiler):
    """Observe the frozen parser's real compiler calls without changing parsing."""
    original, count, queries = base.get, 0, []
    with (out / "dependency-graph-progress.log").open("x") as progress:
        def observed(command, cwd):
            nonlocal count
            if len(command) != 3 or command[:2] != [compiler, "--src-deps"]:
                return original(command, cwd)
            source, started = Path(command[2]), time.time()
            before = sha(source)
            result = original(command, cwd)
            if sha(source) != before:
                raise ValueError("Source changed during original compiler dependency query")
            count += 1
            row = {"source": source.relative_to(repo).as_posix(), "source_sha256": before,
                "compiler_returned_text_sha256": hashlib.sha256(result.encode()).hexdigest(),
                "elapsed_seconds": time.time() - started, "query": count,
                "acceptance": "compiler-source-query-observation-only"}
            queries.append(row)
            progress.write(json.dumps(row, sort_keys=True) + "\n")
            progress.flush()
            if count == 1 or count % 100 == 0:
                print("ea06 dependency graph progress " + json.dumps({
                    "completed_queries": count, "last_source": row["source"]}), flush=True)
            return result
        base.get = observed
        try:
            records = base.graph(repo, base.OWNED, compiler)
        finally:
            base.get = original
    base.check_sources(repo, records)
    if len(queries) != len(records) or {q["source"] for q in queries} != {
            row["source"] for row in records.values()}:
        raise ValueError("Incomplete original compiler source-query observations")
    once(out / "dependency-graph-queries.json", {"queries": queries,
        "compiler_sha256": sha(Path(compiler)), "parser": "unchanged frozen hosted graph",
        "acceptance": "compiler-source-query-observation-only"})
    return records


def baseline_closure(base, required):
    """Follow only the same compiler-derived edges; do not reparse any source."""
    pending, baseline = list(base.BASELINE_ROOTS), {}
    while pending:
        module = pending.pop()
        if module in baseline:
            continue
        if module not in required:
            raise ValueError("Baseline is absent from complete compiler-derived closure")
        baseline[module] = required[module]
        pending.extend(required[module]["project_imports"])
    return baseline


def donor_source_identity(base, repo, out, baseline):
    """Require the widened inherited graph to have the donor's exact source bytes."""
    environment = os.environ.copy()
    environment.update(GIT_NO_REPLACE_OBJECTS="1", GIT_NO_LAZY_FETCH="1", GIT_OPTIONAL_LOCKS="0")
    raw = subprocess.check_output(["git", "--no-replace-objects", "ls-tree", "-r", "-z", base.DONOR],
        cwd=repo, env=environment)
    tree = {}
    for row in raw.split(b"\0"):
        if not row:
            continue
        metadata, name = row.split(b"\t", 1)
        mode, kind, oid = metadata.decode().split()
        tree[name.decode()] = (mode, kind, oid)
    records = {}
    for module, row in baseline.items():
        path = repo / row["source"]
        data = path.read_bytes()
        oid = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
        if tree.get(row["source"]) != ("100644", "blob", oid) or hashlib.sha256(data).hexdigest() != row["source_sha256"]:
            raise ValueError("Inherited source differs from authenticated donor commit: " + module)
        records[module] = {"source": row["source"], "donor_git_blob": oid,
            "source_sha256": row["source_sha256"]}
    once(out / "donor-source-equality.json", {"schema": "ea06-disc-raw-donor-source-equality/v1",
        "proof_commit": base.PROOF, "donor_commit": base.DONOR, "modules": records,
        "acceptance": "source-identity-only-native-no-build-qualification-still-required"})


def admit(base, repo, out, ci):
    base.verify_overlay(repo, repo / ".lean-ci")
    run = run_path(base, repo)
    run.mkdir(parents=True, exist_ok=False)
    plan = ci.plan(repo, contribution=repo / base.MANIFEST)
    if plan["roots"] != base.OWNED or plan["whole_project"] or plan["source_commit"] != base.PROOF:
        raise ValueError("Common plan differs from exact ten-root scope")
    once(run / "plan.json", plan)
    once(run / "summary.json", {"schema": ci.SCHEMA, "plan": plan,
        "identity": read(out / "identity.json"), "started_unix": time.time(),
        "status": "staged-prerequisites-running", "acceptance": "none"})
    once(out / "active-run.json", {"run": str(run), "proof_commit": base.PROOF})
    compiler = os.environ["JAIN_REAL_LEAN"]
    notice("admission: original compiler parses complete owned dependency graph")
    required = required_graph(base, repo, out, compiler)
    notice("admission: derive baseline closure from the same compiler records")
    baseline = baseline_closure(base, required)
    if (len(baseline) != base.BASELINE_COUNT or set(baseline) & (set(base.OWNED) | set(base.EXTRA))
            or set(required) != set(baseline) | set(base.OWNED) | set(base.EXTRA)):
        raise ValueError("Unexpected project dependency; refusing every unlisted miss")
    if sorted({m for n in base.OWNED + base.EXTRA for m in required[n]["package_imports"]}) != base.EXTERNAL_ROOTS:
        raise ValueError("Native package probe scope differs")
    if any(required[n] != baseline[n] for n in baseline):
        raise ValueError("Baseline direct source graph differs")
    base.validate_native_retry_scope(repo, out, required, baseline)
    donor_source_identity(base, repo, out, baseline)
    for package in read(repo / "lake-manifest.json")["packages"]:
        path = repo / ".lake/packages" / package["name"]
        if package["type"] != "git" or base.get(["git", "rev-parse", "HEAD"], path) != package["rev"]:
            raise ValueError("Locked external package revision differs")
        if base.get(["git", "status", "--porcelain", "--untracked-files=all"], path):
            raise ValueError("Locked package source checkout is dirty")
    once(out / "source-graph.json", {"proof_commit": base.PROOF, "modules": required,
        "baseline_modules": sorted(baseline), "extra": base.EXTRA, "owned": base.OWNED})
    base.no_outputs(repo, base.OWNED + base.EXTRA)
    once(out / "staged-binding.json", {"schema": "ea06-staged-admission/v1",
        "proof_commit": base.PROOF, "controller_files": controller_files(base),
        "run_id": os.environ.get("GITHUB_RUN_ID"), "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "repo": str(repo), "output": str(out), "jobs": JOBS, "memory_mib": MEMORY_MIB,
        "stage_environment": stage_environment(),
        "owned_roots": base.OWNED, "prerequisites": base.EXTRA,
        "prerequisite_order": prerequisite_order(base, required),
        "runtime_qualification_sha256": sha(out / "runtime-qualification.json"),
        "source_graph_sha256": sha(out / "source-graph.json"),
        "donor_source_equality_sha256": sha(out / "donor-source-equality.json"),
        "native_retry_scope_sha256": sha(out / "native-retry-scope.json"),
        "plan_sha256": sha(run / "plan.json"), "acceptance": "admission-progress-only"})


def hydrate(base, repo, out, ci):
    graph = check_binding(base, repo, out)
    base.no_outputs(repo, base.OWNED + base.EXTRA)
    command = ["lake", "--no-build", "--rehash", "--no-ansi", "--wfail", "build",
        *["+" + m + ":olean" for m in [*base.BASELINE_ROOTS, *base.EXTERNAL_ROOTS]]]
    code = captured(command, repo, os.environ.copy(), out / "native-hydration.log", "native no-build hydration")
    once(out / "native-hydration.json", {"command": command, "exit_code": code,
        "project_compilation_permitted": False, "acceptance": "dependency-progress-only"})
    if code:
        raise ValueError("Incomplete native hydration; no cold dependency fallback")
    base.no_outputs(repo, base.OWNED + base.EXTRA)
    inherited = {}
    for module in graph["baseline_modules"]:
        stem = repo / ".lake/build/lib/lean" / Path(*module.split("."))
        paths = [Path(str(stem) + suffix) for suffix in base.PARTS]
        if not all(p.is_file() for p in paths):
            raise ValueError("Incomplete inherited six-facet output: " + module)
        inherited[module] = {str(p): sha(p) for p in paths}
    once(out / "inherited-artifacts.json", inherited)
    once(out / "external-library-artifacts.json", base.package_inventory(repo))
    check_binding(base, repo, out)
    once(out / "staged-hydration-binding.json", {
        "admission_sha256": sha(out / "staged-binding.json"),
        "native_hydration_sha256": sha(out / "native-hydration.json"),
        "inherited_sha256": sha(out / "inherited-artifacts.json"),
        "external_sha256": sha(out / "external-library-artifacts.json"),
        "acceptance": "qualified-dependency-progress-only"})


def check_hydration(base, repo, out, rehash_bodies=False):
    binding = read(out / "staged-hydration-binding.json")
    for key, name in (("admission_sha256", "staged-binding.json"),
            ("native_hydration_sha256", "native-hydration.json"),
            ("inherited_sha256", "inherited-artifacts.json"),
            ("external_sha256", "external-library-artifacts.json")):
        if binding[key] != sha(out / name):
            raise ValueError("Native hydration evidence binding changed")
    if read(out / "native-hydration.json")["exit_code"] != 0:
        raise ValueError("Native dependency admission did not succeed")
    if rehash_bodies:
        inherited = read(out / "inherited-artifacts.json")
        if any(not Path(p).is_file() or sha(Path(p)) != h for row in inherited.values() for p, h in row.items()):
            raise ValueError("Qualified inherited six-facet body changed")
        if base.package_inventory(repo) != read(out / "external-library-artifacts.json"):
            raise ValueError("Complete package artifacts or source checkouts changed")


def prerequisite_records(base, out):
    rows = []
    for module in read(out / "staged-binding.json")["prerequisite_order"]:
        path = out / "prerequisite-receipts" / (module + ".json")
        if not path.exists():
            break
        row = read(path)
        if row["module"] != module:
            raise ValueError("Prerequisite receipt order differs")
        rows.append(row)
    return rows


def prerequisite(base, repo, out, ci, index):
    graph = check_binding(base, repo, out)
    check_hydration(base, repo, out)
    ordered = prerequisite_order(base, graph["modules"])
    rows = prerequisite_records(base, out)
    if index not in range(1, 85) or len(rows) != index - 1 or any(r["status"] != "passed" for r in rows):
        raise ValueError("Prerequisite stages must run exactly once in admitted order")
    for row in rows:
        if any(not Path(p).is_file() or sha(Path(p)) != h for p, h in row["outputs_sha256"].items()):
            raise ValueError("Earlier fresh prerequisite output changed")
    module = ordered[index - 1]
    base.no_outputs(repo, base.OWNED + ordered[index - 1:])
    source = repo / graph["modules"][module]["source"]
    stem = repo / ".lake/build/lib/lean" / Path(*module.split("."))
    stem.parent.mkdir(parents=True, exist_ok=True)
    deps = base.get([os.environ["JAIN_REAL_LEAN"], "--deps", str(source)], repo).splitlines()
    inputs = ci.dependency_artifacts(repo, deps)
    command = [os.environ["LEAN"], "-DwarningAsError=true", "-j1", "-M" + str(MEMORY_MIB),
        "-o", str(stem) + ".olean", "-i", str(stem) + ".ilean", str(source)]
    started, log = time.time(), out / "prerequisite-logs" / (module + ".log")
    notice("prerequisite " + str(index) + "/84 starting: " + module)
    code = captured(command, repo, os.environ.copy(), log, "prerequisite " + str(index) + "/84")
    outputs = {str(Path(str(stem) + suffix)): sha(Path(str(stem) + suffix)) for suffix in base.PARTS
               if Path(str(stem) + suffix).is_file()}
    stable = ci.dependency_artifacts(repo, deps) == inputs and sha(source) == graph["modules"][module]["source_sha256"]
    row = {"module": module, "command": command, "exit_code": code,
        "compiler_sha256": sha(Path(os.environ["JAIN_REAL_LEAN"])), "source_sha256": sha(source),
        "inputs_stable": stable, "imports_sha256": inputs, "outputs_sha256": outputs,
        "log_sha256": sha(log), "elapsed_seconds": time.time() - started,
        "status": "passed" if code == 0 and stable and len(outputs) == len(base.PARTS) else "failed"}
    once(out / "prerequisite-receipts" / (module + ".json"), row)
    update(out / "prerequisite-results.json", {"records": [*rows, row],
        "exact_allowlist": base.EXTRA, "acceptance": "dependency-progress-only"})
    notice("prerequisite " + str(index) + "/84 recorded " + row["status"] + ": " + module)
    if row["status"] != "passed":
        raise ValueError("Named prerequisite failed; owned proofs remain blocked")
    check_binding(base, repo, out)


class StrictObserver:
    """Read only common output; never select a root or affect the common gate."""
    def __init__(self, base, repo, out):
        self.base, self.repo, self.out = base, repo, out
        self.stop = threading.Event()
        self.thread = threading.Thread(target=self.watch, daemon=True)

    def watch(self):
        run = run_path(self.base, self.repo)
        log_path = run / "logs/fresh-driver.log"
        log, started, seen, last, tick = None, set(), set(), None, 0.0
        discard_line = False
        try:
            with (self.out / "strict-observer.log").open("x") as events:
                def emit(kind, module, status=None):
                    value = {"time_unix": time.time(), "kind": kind, "module": module,
                        "recorded_status": status, "acceptance": "observation-only"}
                    events.write(json.dumps(value, sort_keys=True) + "\n")
                    events.flush()
                    notice("fresh root " + kind + ": " + module + (" [" + status + "]" if status else ""))
                while not self.stop.wait(2):
                    if log is None and log_path.is_file():
                        log = log_path.open()
                    if log is not None:
                        # Audit expression rows can be very long. Inspect bounded
                        # complete command lines only; retain every byte on disk.
                        for line in iter(lambda: log.readline(8192), ""):
                            if not line.endswith("\n"):
                                discard_line = True
                                continue
                            if discard_line:
                                discard_line = False
                                continue
                            if not line.startswith("+ ") or "-DwarningAsError=true" not in line:
                                continue
                            try:
                                command = shlex.split(line[2:])
                            except ValueError:
                                continue
                            for module in self.base.OWNED:
                                source = str(self.repo.joinpath(*module.split(".")).with_suffix(".lean"))
                                if command[-1:] == [source] and module not in started:
                                    started.add(module)
                                    last = module
                                    emit("started", module)
                    try:
                        rows = read(run / "strict-results.json")["records"]
                    except (FileNotFoundError, json.JSONDecodeError, KeyError):
                        rows = []
                    for row in rows:
                        module, status = row.get("module"), row.get("status")
                        if module in self.base.OWNED and module not in seen and status in {
                                "passed", "failed", "blocked-by-failed-owned-import"}:
                            seen.add(module)
                            emit("recorded", module, status)
                    if time.monotonic() - tick >= 30:
                        print("ea06 strict heartbeat " + json.dumps({"active_root": last,
                            "recorded_roots": len(seen), "resources": resources(self.repo)}), flush=True)
                        tick = time.monotonic()
        except Exception as exc:
            # An observer failure is visible but cannot produce or replace gate evidence.
            print("ea06 observer unavailable: " + repr(exc), flush=True)
        finally:
            if log is not None:
                log.close()

    def __enter__(self):
        self.thread.start()
        return self

    def __exit__(self, *args):
        self.stop.set()
        self.thread.join(timeout=5)


def strict(base, repo, out, ci):
    graph = check_binding(base, repo, out)
    check_hydration(base, repo, out, rehash_bodies=True)
    rows = prerequisite_records(base, out)
    if len(rows) != 84 or any(row["status"] != "passed" for row in rows):
        raise ValueError("All exact 84 prerequisites must have passed")
    for row in rows:
        if len(row["outputs_sha256"]) != len(base.PARTS) or any(
                not Path(p).is_file() or sha(Path(p)) != h for p, h in row["outputs_sha256"].items()):
            raise ValueError("Fresh prerequisite outputs changed")
    base.no_outputs(repo, base.OWNED)
    run = run_path(base, repo)
    summary = read(run / "summary.json")
    code = 1
    try:
        summary["status"] = "strict-running"
        update(run / "summary.json", summary)
        command = ["lake", "env", sys.executable, str(repo / "tools/lean/ci.py"), "--repo", str(repo),
            "--state", str(repo / ".lean-ci"), "_strict", "--plan", str(run / "plan.json"),
            "--run", str(run), "--memory-mib", str(MEMORY_MIB)]
        with StrictObserver(base, repo, out):
            code = captured(command, repo, os.environ.copy(), run / "logs/fresh-driver.log", "common exact ten-root strict gate")
        ci.check_sources(repo, read(run / "plan.json"))
        base.controls(repo, out)
        check_binding(base, repo, out)
        base.check_sources(repo, graph["modules"])
        base.verify_overlay(repo, repo / ".lean-ci")
        check_hydration(base, repo, out, rehash_bodies=True)
        summary["status"] = "strict-roots-passed-review-required" if code == 0 else "failed"
        return code
    finally:
        if summary["status"] == "strict-running":
            summary["status"] = "interrupted-or-invalidated"
            code = code or 1
        summary.update(finished_unix=time.time(), elapsed_seconds=time.time() - summary["started_unix"],
                       exit_code=code, acceptance="none")
        update(run / "summary.json", summary)



RAW_TRANSPORT_LIMIT = 8 * 1024**3
ARCHIVE_TRANSPORT_LIMIT = 2 * 1024**3
MANIFEST_TRANSPORT_LIMIT = 16 * 1024**2


class BoundedArchiveWriter:
    """Bound compressed bytes before they reach the private archive file."""
    def __init__(self, stream, limit):
        self.stream, self.limit, self.written = stream, limit, 0
        self.name = stream.name

    def write(self, data):
        if self.written + len(data) > self.limit:
            raise ValueError("Compressed raw archive exceeds the 2 GiB bounded transport budget")
        written = self.stream.write(data)
        self.written += written
        return written

    def tell(self):
        return self.written

    def flush(self):
        return self.stream.flush()


def pack_large(base, repo, state, out):
    """Exact frozen base.pack member scope with separately bounded raw transport."""
    controller = Path(__file__).resolve().parents[2]
    run = state / "runs" / ("disc-raw-full-convergence-ea06-" + base.PROOF)
    files = {}
    for p in sorted(out.rglob("*")):
        if p.is_file() and "packet" not in p.relative_to(out).parts and p.suffix in (".json", ".log"):
            files["control/" + p.relative_to(out).as_posix()] = p
    if run.is_dir():
        for p in sorted(run.rglob("*")):
            if not p.is_file():
                continue
            relative = p.relative_to(run)
            if relative.parts[0] == "strict":
                if not any(relative == Path("strict") / Path(*m.split(".")).with_suffix(s)
                           for m in base.OWNED for s in base.PARTS):
                    continue
            elif relative.parts[0] != "logs" and not (len(relative.parts) == 1 and p.suffix == ".json"):
                raise ValueError("Unexpected common run evidence")
            files["run/" + relative.as_posix()] = p
    for module in base.OWNED + base.EXTRA:
        source = repo.joinpath(*module.split(".")).with_suffix(".lean")
        if source.is_file():
            files["source/" + source.relative_to(repo).as_posix()] = source
        if module in base.EXTRA:
            stem = repo / ".lake/build/lib/lean" / Path(*module.split("."))
            for suffix in base.PARTS:
                p = Path(str(stem) + suffix)
                if p.is_file():
                    files["prerequisites/" + Path(*module.split(".")).as_posix() + suffix] = p
    for name in (*base.CONTROLS, base.MANIFEST):
        if (repo / name).is_file():
            files["source/" + name] = repo / name
    for name in (base.HELPER, base.WORKFLOW):
        files["controller/" + name] = controller / name
    if any(p.is_symlink() for p in files.values()):
        raise ValueError("Raw evidence may not contain symbolic links")
    inventory = {name: {"sha256": sha(p), "bytes": p.stat().st_size} for name, p in files.items()}
    diagnostics = out.parent / (out.name + "-transport")
    diagnostics.mkdir(parents=True, exist_ok=False)
    total = sum(row["bytes"] for row in inventory.values())
    once(diagnostics / "inventory.json", {
        "schema": "ea06-raw-transport-inventory/v1",
        "proof_commit": base.PROOF,
        "controller_commit": base.get(["git", "rev-parse", "HEAD"], controller),
        "run_id": os.environ.get("GITHUB_RUN_ID"),
        "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "checkpoint_label": out.name, "files": inventory,
        "member_count": len(inventory), "uncompressed_bytes_excluding_manifest": total,
        "scope": "unchanged frozen base.pack member selection",
        "acceptance": "transport-inventory-only"})
    summary = {
        "schema": "ea06-raw-transport-summary/v1",
        "inventory_sha256": sha(diagnostics / "inventory.json"),
        "status": "inventory-recorded", "checkpoint_label": out.name,
        "uncompressed_bytes_excluding_manifest": total,
        "maximum_uncompressed_bytes_excluding_manifest": RAW_TRANSPORT_LIMIT,
        "maximum_manifest_bytes": MANIFEST_TRANSPORT_LIMIT,
        "maximum_compressed_archive_bytes": ARCHIVE_TRANSPORT_LIMIT,
        "acceptance": "transport-only-no-proof-acceptance"}
    once(diagnostics / "summary.json", summary)
    try:
        if total > RAW_TRANSPORT_LIMIT:
            raise ValueError("Raw evidence exceeds the 8 GiB bounded transport budget")
        snapshot = diagnostics / "independent-raw"
        snapshot.mkdir()
        for name, path in files.items():
            target = snapshot / name
            target.parent.mkdir(parents=True, exist_ok=True)
            if sha(path) != inventory[name]["sha256"]:
                raise ValueError("Evidence changed before raw snapshot linking")
            os.link(path, target)
            if sha(path) != inventory[name]["sha256"] or sha(target) != inventory[name]["sha256"]:
                raise ValueError("Evidence changed during raw snapshot linking")
        manifest = {"schema": "disc-raw-full-convergence-hosted-raw-evidence-ea06/v1", "action": base.ACTION,
            "proof_commit": base.PROOF, "controller_commit": base.get(["git", "rev-parse", "HEAD"], controller),
            "owned_roots": base.OWNED, "audit_roots": base.AUDITS, "allowed_prerequisites": base.EXTRA,
            "files": inventory, "borrowed_dependency_bodies_included": False,
            "acceptance": "raw-evidence-only-independent-axiom-and-original-contract-review-required"}
        base.write(snapshot / "manifest.json", manifest)
        manifest_path = snapshot / "manifest.json"
        if manifest_path.stat().st_size > MANIFEST_TRANSPORT_LIMIT:
            raise ValueError("Raw manifest exceeds the 16 MiB bounded transport budget")
        manifest_sha = sha(manifest_path)
        once(diagnostics / "snapshot-complete.json", {
            "schema": "ea06-complete-raw-transport-snapshot/v1",
            "inventory_sha256": sha(diagnostics / "inventory.json"),
            "manifest_sha256": manifest_sha, "member_count": len(inventory) + 1,
            "uncompressed_bytes_excluding_manifest": total,
            "manifest_bytes": manifest_path.stat().st_size,
            "scope": "all exact original evidence members; no caches or inherited bodies",
            "acceptance": "raw-only-independent-reconciliation-required"})
        summary.update(status="snapshot-complete", manifest_sha256=manifest_sha,
                       manifest_bytes=manifest_path.stat().st_size)
        update(diagnostics / "summary.json", summary)
        packet = out / "packet"
        pending = out / "packet-pending"
        if packet.exists() or pending.exists():
            raise ValueError("Refusing to overwrite an existing raw evidence packet")
        pending.mkdir()
        archive = pending / "evidence.tar.gz"
        # Materialize every recorded member as regular data even when the
        # independent snapshot deliberately shares an inode with its source.
        with archive.open("xb") as raw_archive:
            bounded = BoundedArchiveWriter(raw_archive, ARCHIVE_TRANSPORT_LIMIT)
            with tarfile.open(fileobj=bounded, mode="w:gz", compresslevel=6, dereference=True) as tar:
                tar.add(manifest_path, arcname="manifest.json", recursive=False)
                for name, path in files.items():
                    target = snapshot / name
                    tar.add(target, arcname=name, recursive=False)
                    if sha(path) != inventory[name]["sha256"] or sha(target) != inventory[name]["sha256"]:
                        raise ValueError("Evidence changed during serialization")
        if sha(manifest_path) != manifest_sha:
            raise ValueError("Raw manifest changed during serialization")
        if archive.stat().st_size > ARCHIVE_TRANSPORT_LIMIT:
            raise ValueError("Compressed raw archive exceeds the 2 GiB bounded transport budget")
        shutil.copyfile(manifest_path, pending / "manifest.json")
        if sha(pending / "manifest.json") != manifest_sha:
            raise ValueError("Published manifest copy differs")
        archive_sha = sha(archive)
        (pending / "evidence.sha256").write_text(archive_sha + "  evidence.tar.gz\n")
        summary.update(status="complete", archive_sha256=archive_sha,
                       compressed_archive_bytes=archive.stat().st_size)
        pending.rename(packet)
        update(diagnostics / "summary.json", summary)
    except Exception as error:
        summary.update(status="failed", error=str(error))
        (diagnostics / "pack-error.log").write_text(traceback.format_exc())
        update(diagnostics / "summary.json", summary)
        raise


def checkpoint(base, repo, out, label):
    if label not in LABELS:
        raise ValueError("Unexpected checkpoint label")
    destination = out.parent / "export-progress" / label
    destination.mkdir(parents=True, exist_ok=False)
    stages = ("admit", "hydrate", "strict", *("prerequisite-" + str(i) for i in range(1, 85)))
    names = {"runtime-qualification.json", "runner-provenance.json", "identity.json",
        "donor-run.json", "donor-artifact.json", "donor-checkpoint.json", "resource-plan.json",
        "donor-restore.json", "donor-restore.log", "donor-source-equality.json", "native-retry-scope.json", "runner-resources.json", "active-run.json",
        "source-graph.json", "dependency-graph-queries.json", "dependency-graph-progress.log",
        "inherited-artifacts.json", "external-library-artifacts.json", "native-hydration.json",
        "native-hydration.log", "staged-binding.json", "staged-hydration-binding.json",
        "prerequisite-results.json", "strict-observer.log"}
    names.update("control-error-" + phase + ".log" for phase in ("runtime", "fetch", "check", "_run", "pack"))
    names.update("staged-" + stage + ".log" for stage in stages)
    names.update("staged-error-" + stage + ".log" for stage in (*stages, "checkpoint", "_phase"))
    names.update(directory + "/" + stage + ".json"
        for directory in ("staged-starts", "staged-finishes") for stage in stages)
    names.update("prerequisite-logs/" + module + ".log" for module in base.EXTRA)
    names.update("prerequisite-receipts/" + module + ".json" for module in base.EXTRA)
    # A fixed allowlist, not a recursive extension scan. No donor/runtime/cache body
    # or previous packet is eligible. The frozen pack adds only its exact evidence scope.
    eligible = []
    for name in sorted(names):
        path = out / name
        if not path.exists() and not path.is_symlink():
            continue
        if not path.is_file() or any(p.is_symlink() for p in (path, *path.parents) if p != out and p.is_relative_to(out)):
            raise ValueError("Nonregular raw checkpoint input: " + name)
        eligible.append(path)
    if sum(path.stat().st_size for path in eligible) > 256 * 1024**2:
        raise ValueError("Progress input exceeds bounded copy budget")
    for path in eligible:
        relative = path.relative_to(out)
        target = destination / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        before = sha(path)
        shutil.copyfile(path, target)
        if sha(path) != before or sha(target) != before:
            raise ValueError("Raw checkpoint input changed during copying")
    controller = Path(__file__).resolve().parents[2]
    controller_sources = {}
    for name in (HELPER, WORKFLOW, base.NATIVE_RETRY_SCOPE):
        path = controller / name
        if path.is_symlink() or not path.is_file():
            raise ValueError("Missing regular staged controller source")
        raw = path.read_bytes()
        relative = "controller-source/" + name + ".log"
        target = destination / relative
        target.parent.mkdir(parents=True, exist_ok=True)
        with target.open("xb") as f:
            f.write(raw)
        controller_sources[name] = {"sha256": hashlib.sha256(raw).hexdigest(),
            "bytes": len(raw), "text": raw.decode("utf-8"), "packet_member": "control/" + relative}
    once(destination / "staged-controller-source.json", {
        "schema": "ea06-staged-controller-source/v1", "acceptance": "raw-source-only",
        "files": controller_sources})
    once(destination / "staged-checkpoint.json", {"schema": "ea06-staged-checkpoint/v1",
        "label": label, "proof_commit": base.PROOF,
        "controller_commit": os.environ.get("GITHUB_SHA"),
        "run_id": os.environ.get("GITHUB_RUN_ID"), "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
        "acceptance": "diagnostic-and-dependency-progress-only-no-action-acceptance",
        "final_gate": "unchanged common exact ten-root _strict plus exhaustive Audit and independent reviews"})
    pack_large(base, repo, repo / ".lean-ci", destination)
    print("ea06 immutable raw checkpoint " + str(destination), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    parser.add_argument("command", choices=(*PHASES, "checkpoint", "_phase"))
    parser.add_argument("--phase", choices=PHASES)
    parser.add_argument("--index", type=int)
    parser.add_argument("--label", choices=LABELS)
    args = parser.parse_args()
    phase = args.phase if args.command == "_phase" else args.command
    if phase == "prerequisite":
        if args.index not in range(1, 85):
            parser.error("Prerequisite index must be one of the exact 84 stages")
    elif args.index is not None:
        parser.error("Only a prerequisite stage accepts an index")
    repo, out = args.repo.resolve(), args.output.resolve()
    out.mkdir(parents=True, exist_ok=True)
    base = load_base()
    try:
        if args.command == "checkpoint":
            checkpoint(base, repo, out, args.label)
            return 0
        # Authentication precedes importing any unchanged common controller.
        base.controls(repo, out)
        controller_files(base)
        ci = base.load_ci(repo)
        if args.command != "_phase":
            env = base.common_environment(repo, repo / ".lean-ci", ci)
            env.update(JAIN_LEAN_JOBS=str(JOBS), JAIN_LEAN_MEMORY_MIB=str(MEMORY_MIB))
            command = ["lake", "env", sys.executable, str(Path(__file__).resolve()),
                "--repo", str(repo), "--output", str(out), "_phase", "--phase", args.command]
            if args.index is not None:
                command += ["--index", str(args.index)]
            suffix = args.command + ("-" + str(args.index) if args.index is not None else "")
            return captured(command, repo, env, out / ("staged-" + suffix + ".log"), suffix, relay=True)
        if args.phase is None:
            raise ValueError("Missing internal stage")
        base.verify_overlay(repo, repo / ".lean-ci")
        if os.environ.get("JAIN_LEAN_JOBS") != str(JOBS) or os.environ.get("JAIN_LEAN_MEMORY_MIB") != str(MEMORY_MIB):
            raise ValueError("Staged resource admission differs")
        stage = args.phase + ("-" + str(args.index) if args.phase == "prerequisite" else "")
        started = time.time()
        notice("stage starting: " + stage)
        once(out / "staged-starts" / (stage + ".json"), {"stage": stage, "started_unix": started,
            "resources": resources(repo), "acceptance": "observation-only"})
        code = 0
        if args.phase == "admit":
            admit(base, repo, out, ci)
        elif args.phase == "hydrate":
            hydrate(base, repo, out, ci)
        elif args.phase == "prerequisite":
            prerequisite(base, repo, out, ci, args.index)
        else:
            code = strict(base, repo, out, ci)
        once(out / "staged-finishes" / (stage + ".json"), {"stage": stage, "exit_code": code,
            "elapsed_seconds": time.time() - started, "resources": resources(repo),
            "acceptance": "recorded-stage-result-only"})
        notice("stage finished: " + stage + "; exit " + str(code))
        return code
    except Exception:
        suffix = (args.phase or args.command) + ("-" + str(args.index) if args.index is not None else "")
        (out / ("staged-error-" + suffix + ".log")).write_text(traceback.format_exc())
        raise


if __name__ == "__main__":
    sys.exit(main())
