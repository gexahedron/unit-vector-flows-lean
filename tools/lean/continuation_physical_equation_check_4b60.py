#!/usr/bin/env python3
"""Receipt-qualified legacy dependencies, followed by unchanged common strict checks.

This lane does not rewrite legacy receipts or install synthetic Lake traces.
The archived compiler outputs are admitted only when their original sources,
compiler, configuration, imported artifacts and output hashes all match.
Every contribution root is excluded from reuse and checked by ci.strict_check.
"""
from __future__ import annotations

import argparse
import contextlib
import hashlib
import importlib.util
import json
import os
from pathlib import Path, PurePosixPath
import re
import shutil
import subprocess
import sys
import tarfile
import time
import zipfile

HERE = Path(__file__).resolve()
PREFIX = "JainFirst.Unconditional.ContinuationPhysicalEquation."
ACTION = "continuation-maps--breaking-physical-equation"
CONTRIBUTION = "ci/lean/contributions/continuation-physical-equation-20261209-4b60.json"
IMPLEMENTATIONS = [PREFIX + name for name in ("Generic", "Family", "Retained", "Paper")]
AUDITS = [PREFIX + "Audit"]
OWNED_ROOTS = sorted(IMPLEMENTATIONS + AUDITS)
REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/continuation-physical-equation-20261209-4b60"
ARTIFACT = 16065025729
PRODUCER_RUN = 47827148250
PRODUCER_HEAD = "bf30ba2383dc7f624148f861c7e22d18ffd1a4ff"
ZIP_HASH = "190c9110ada76e7eb65814b6071170aa9acea31cfe1240bcca93e360d14fc0e8"
ZIP_BYTES = 1041862870
GZIP_HASH = "eab7d7cfbd5ee00167f12ae1adc256fec72d45fade52610d93d97c5467399fef"
INVENTORY_HASH = "5ffa099b0ec8fcd1d49b7b8261f3cd7668c6a1ace2670dfb6b89f4378b4ff216"
COMPILER_HASH = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
CONFIGS = ("lean-toolchain", "lakefile.toml", "lake-manifest.json")
_QUALIFICATION_HASHES = {}


def require(condition, message):
    if not condition:
        raise ValueError(message)


def validate_spec(spec):
    require(isinstance(spec, dict) and set(spec) == {"action", "roots", "audits"},
            "Contribution must contain exactly the action, implementation roots and audit roots")
    require(spec["action"] == ACTION and isinstance(spec["roots"], list)
            and sorted(spec["roots"]) == sorted(IMPLEMENTATIONS)
            and spec["audits"] == AUDITS,
            "Contribution is not the exact four implementation roots and exhaustive audit")
    return OWNED_ROOTS


def validate_plan_scope(plan):
    require(plan["roots"] == OWNED_ROOTS and plan["audits"] == AUDITS
            and plan["action"] == ACTION,
            "Plan must freshly check the exact five owned roots and original action")


def digest(path):
    with Path(path).open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def qualification_digest(path):
    """Memoize immutable qualification inputs; any filesystem change invalidates it."""
    path = Path(path)
    stat = path.stat()
    key = (stat.st_dev, stat.st_ino, stat.st_size, stat.st_mtime_ns, stat.st_ctime_ns)
    if key not in _QUALIFICATION_HASHES:
        _QUALIFICATION_HASHES[key] = digest(path)
    return _QUALIFICATION_HASHES[key]


def write_json(path, value):
    path.parent.mkdir(parents=True, exist_ok=True)
    temporary = path.with_suffix(path.suffix + ".tmp")
    temporary.write_text(json.dumps(value, indent=2, sort_keys=True) + "\n")
    temporary.replace(path)


def safe_relative(name):
    path = PurePosixPath(name)
    require(name and not path.is_absolute() and ".." not in path.parts
            and "\\" not in name, "Unsafe archive path: " + name)
    return Path(*path.parts)


def logical_relative(name):
    bits = name.split("/unit-vector-flows-lean/", 1)
    require(len(bits) == 2, "Unexpected original input path: " + name)
    return safe_relative(bits[1])


def imports(source):
    """Strip nested Lean comments before reading import headers."""
    text, out, depth, pos = source.read_text(), [], 0, 0
    while pos < len(text):
        if text.startswith("/-", pos):
            depth += 1
            pos += 2
            continue
        if depth and text.startswith("-/", pos):
            depth -= 1
            pos += 2
            continue
        if not depth and text.startswith("--", pos):
            while pos < len(text) and text[pos] != "\n":
                pos += 1
            continue
        if not depth or text[pos] == "\n":
            out.append(text[pos])
        pos += 1
    require(depth == 0, "Unclosed source comment: " + str(source))
    return re.findall(r"(?m)^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)", "".join(out))


def load_ci(repo):
    spec = importlib.util.spec_from_file_location("physical_equation_common_ci", repo / "tools/lean/ci.py")
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    return module


def hosted_guard(repo):
    require(os.environ.get("GITHUB_ACTIONS") == "true"
            and os.environ.get("RUNNER_ENVIRONMENT") == "github-hosted"
            and os.environ.get("RUNNER_OS") == "Linux", "Use this lane's isolated hosted Linux job")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_EVENT_NAME") == "push"
            and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH,
            "Unexpected repository/event/source branch")
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo, text=True).strip()
    require(head == os.environ.get("GITHUB_SHA"), "Checkout is not the event's exact commit")
    return head


def graph(repo, roots):
    edges, order, active = {}, [], set()
    def visit(module):
        require(module not in active, "Cyclic project imports: " + module)
        if module in edges:
            return
        source = repo.joinpath(*module.split(".")).with_suffix(".lean")
        require(source.is_file(), "Missing actual project source: " + module)
        active.add(module)
        edges[module] = imports(source)
        for dependency in edges[module]:
            if dependency.startswith("JainFirst."):
                visit(dependency)
        active.remove(module)
        order.append(module)
    for module in roots:
        visit(module)
    return edges, order


def validate_archive_provider(artifact, run):
    require(artifact["id"] == ARTIFACT and not artifact["expired"]
            and artifact["size_in_bytes"] == ZIP_BYTES
            and artifact["digest"] == "sha256:" + ZIP_HASH
            and artifact["workflow_run"]["id"] == PRODUCER_RUN
            and artifact["workflow_run"]["head_sha"] == PRODUCER_HEAD,
            "The pinned historical artifact provider changed")
    require(run["id"] == PRODUCER_RUN and run["head_sha"] == PRODUCER_HEAD
            and run["run_attempt"] == 1 and run["conclusion"] == "success"
            and run["repository"]["full_name"] == REPOSITORY
            and run["path"] == ".github/workflows/endpoint-caps-validation.yml",
            "The historical producer identity changed")


def fetch_archive(state):
    provenance = state / "provenance"
    provenance.mkdir(parents=True, exist_ok=True)
    for name, endpoint in (
        ("artifact-provider.json", f"repos/{REPOSITORY}/actions/artifacts/{ARTIFACT}"),
        ("producer-run.json", f"repos/{REPOSITORY}/actions/runs/{PRODUCER_RUN}"),
    ):
        data = subprocess.check_output(["gh", "api", endpoint], text=True)
        (provenance / name).write_text(data + "\n")
    artifact = json.loads((provenance / "artifact-provider.json").read_text())
    run = json.loads((provenance / "producer-run.json").read_text())
    validate_archive_provider(artifact, run)
    archive = state / "endpoint-original.zip"
    with archive.open("wb") as stream:
        subprocess.run(["gh", "api", f"repos/{REPOSITORY}/actions/artifacts/{ARTIFACT}/zip"],
                       stdout=stream, check=True)
    require(archive.stat().st_size == ZIP_BYTES and digest(archive) == ZIP_HASH,
            "Historical archive bytes differ from the pinned provider digest")
    return archive


class DigestReader:
    def __init__(self, stream):
        self.stream, self.hash = stream, hashlib.sha256()
    def read(self, size=-1):
        data = self.stream.read(size)
        self.hash.update(data)
        return data


def extract_verified(archive, state, wanted):
    destination = state / "historical"
    require(not destination.exists(), "Historical extraction destination already exists")
    destination.mkdir()
    with zipfile.ZipFile(archive) as outer:
        raw = outer.read("inventory.json")
        require(hashlib.sha256(raw).hexdigest() == INVENTORY_HASH, "Original inventory hash differs")
        inventory = json.loads(raw)
        require(inventory["repository"] == REPOSITORY
                and inventory["producer_marker"]["compiler_sha256"] == COMPILER_HASH,
                "Original inventory producer/compiler differs")
        (state / "provenance/original-inventory.json").write_bytes(raw)
        selected = set()
        for module in wanted:
            if module not in inventory["accepted_modules"]:
                continue
            stem = "unit-vector-flows-lean/.lake/build/lib/lean/" + module.replace(".", "/")
            selected.update(stem + suffix for suffix in SUFFIXES)
            selected.add(inventory["accepted_modules"][module]["receipt"])
            selected.add("build/logs/" + module + ".log")
        require(selected <= inventory["files"].keys(), "Historical module output set is incomplete")
        seen, copied, total = set(), set(), 0
        with outer.open("project-checkpoint.tar.gz") as compressed:
            reader = DigestReader(compressed)
            with tarfile.open(fileobj=reader, mode="r|gz") as tar:
                for entry in tar:
                    name = entry.name.removeprefix("./")
                    relative = safe_relative(name)
                    if entry.isdir():
                        continue
                    require(entry.isfile() and name not in seen, "Unexpected/duplicate archive entry: " + name)
                    seen.add(name)
                    expected = inventory["files"].get(name)
                    require(expected is not None or name == "inventory.json", "Uninventoried archive entry")
                    target = None
                    if name in selected:
                        target = destination / relative
                        target.parent.mkdir(parents=True, exist_ok=True)
                    h, size = hashlib.sha256(), 0
                    with tar.extractfile(entry) as incoming, (target.open("xb") if target else contextlib.nullcontext()) as outgoing:
                        while block := incoming.read(1024 * 1024):
                            h.update(block)
                            size += len(block)
                            if outgoing is not None:
                                outgoing.write(block)
                    if expected is not None:
                        require(h.hexdigest() == expected["sha256"] and size == expected["bytes"],
                                "Archive member hash/size differs: " + name)
                    else:
                        require(h.hexdigest() == INVENTORY_HASH, "Embedded inventory differs")
                    if target:
                        copied.add(name)
                        total += size
            while reader.read(1024 * 1024):
                pass
            require(reader.hash.hexdigest() == GZIP_HASH, "Inner checkpoint checksum differs")
        require(seen == set(inventory["files"]) | {"inventory.json"}
                and copied == selected, "Full archive inventory or selected extraction differs")
    write_json(state / "provenance/extraction.json", {
        "archive_sha256": ZIP_HASH, "inner_sha256": GZIP_HASH,
        "inventory_sha256": INVENTORY_HASH, "verified_archive_files": len(seen),
        "selected_files": len(copied), "selected_bytes": total,
        "selected_modules": sorted(set(wanted) & inventory["accepted_modules"].keys()),
        "acceptance": "dependency-candidates-only-source-and-import-qualification-still-required"})
    archive.unlink()
    return inventory, destination


def compiler_environment(ci, repo, state, identity):
    env = os.environ.copy()
    prefix = Path(ci.output(["lean", "--print-prefix"], repo))
    real = prefix / "bin/lean"
    require(digest(real) == COMPILER_HASH, "Official pinned Lean compiler bytes changed")
    cache = repo / ".lean-ci/cache" / ci.abi_key(identity)
    cache.mkdir(parents=True, exist_ok=True)
    overlay = state / "toolchains" / ci.abi_key(identity)
    (overlay / "bin").mkdir(parents=True)
    for path in prefix.iterdir():
        if path.name != "bin":
            (overlay / path.name).symlink_to(path, target_is_directory=path.is_dir())
    for path in (prefix / "bin").iterdir():
        if path.name != "lean":
            (overlay / "bin" / path.name).symlink_to(path)
    gate = overlay / "bin/lean"
    shutil.copyfile(repo / "tools/lean/lean_gate.py", gate)
    gate.chmod(0o755)
    env.update(LAKE_ARTIFACT_CACHE="true", LAKE_RESTORE_ARTIFACTS="true",
               LAKE_CACHE_DIR=str(cache), LEAN=str(gate), LEAN_SYSROOT=str(overlay),
               LAKE_OVERRIDE_LEAN="true", JAIN_REAL_LEAN=str(real),
               JAIN_LEAN_SLOTS=str(cache / "worker-slots"), JAIN_LEAN_JOBS="1",
               JAIN_LEAN_MEMORY_MIB="10000")
    selected = subprocess.check_output(["lake", "env", "python3", "-c",
        "import json,os; print(json.dumps({k:os.environ[k] for k in ('LEAN_PATH','LEAN_SRC_PATH') if k in os.environ}))"],
        cwd=repo, env=env, text=True)
    env.update(json.loads(selected))
    return env


def receipt_inputs(repo, record):
    return {str(repo / logical_relative(name)): value
            for name, value in record["source_and_imports_before"].items()}


def qualify_one(ci, repo, history, module, inventory, edges):
    info = inventory["accepted_modules"][module]
    path = history / safe_relative(info["receipt"])
    record = json.loads(path.read_text())
    require(record["module"] == module and record["stable"] is True
            and record["exit_code"] == 0
            and record["source_and_imports_before"] == record["source_and_imports_after"]
            and record["compilerDistribution"]["lean_binary_sha256"] == COMPILER_HASH
            and record["compilerDistribution"]["release"] == "v4.36.0"
            and record["packageOptions"] == [] and record["packageConfiguration"] == {},
            "Invalid original compiler receipt: " + module)
    require(info["source_and_imports"] == record["source_and_imports_before"],
            "Inventory and original receipt disagree: " + module)
    required_sources = {module.replace(".", "/") + ".lean", *CONFIGS}
    required_sources.update(m.replace(".", "/") + ".lean" for m in edges[module] if m.startswith("JainFirst."))
    recorded_relative = {logical_relative(name).as_posix() for name in record["source_and_imports_before"]}
    require(required_sources <= recorded_relative, "Original receipt omits source/config/import: " + module)
    inputs = receipt_inputs(repo, record)
    for name, expected in inputs.items():
        path_now = Path(name)
        require(path_now.is_file() and qualification_digest(path_now) == expected,
                "Current source/import differs from original receipt: " + module + ": " + name)
    stem = ".lake/build/lib/lean/" + module.replace(".", "/")
    require({logical_relative(name).as_posix() for name in record["artifacts"]}
            == {stem + suffix for suffix in SUFFIXES}, "Historical six-artifact domain differs: " + module)
    for name, expected in record["artifacts"].items():
        source = history / "unit-vector-flows-lean" / logical_relative(name)
        require(source.is_file() and qualification_digest(source) == expected, "Historical output bytes differ: " + module)
    log = history / "build/logs" / (module + ".log")
    require(qualification_digest(log) == record["log_sha256"],
            "Historical compiler log differs: " + module)
    for name in record["artifacts"]:
        relative = logical_relative(name)
        target = repo / relative
        require(not target.exists(), "Refusing to overwrite an existing project output: " + str(target))
        target.parent.mkdir(parents=True, exist_ok=True)
        os.link(history / "unit-vector-flows-lean" / relative, target)
    return {"original_receipt": str(path), "original_receipt_sha256": qualification_digest(path),
            "original_log": str(log), "original_log_sha256": record["log_sha256"],
            "source_sha256": inputs[str(repo / (module.replace(".", "/") + ".lean"))],
            "inputs_sha256": inputs,
            "outputs_sha256": {str(repo / logical_relative(k)): v for k, v in record["artifacts"].items()},
            "producer": record.get("ciExecution"), "qualification": "all-original-inputs-and-outputs-rehashed"}


def dependency_input_snapshot(ci, repo, env, module, edges):
    source = ci.module_source(repo, module)
    dependencies = ci.output([env["JAIN_REAL_LEAN"], "--deps", str(source)], repo, env).splitlines()
    inputs = ci.dependency_artifacts(repo, dependencies)
    inputs.update({str(source): ci.digest(source), **{str(repo / n): ci.digest(repo / n) for n in CONFIGS}})
    inputs.update({str(ci.module_source(repo, dep)): ci.digest(ci.module_source(repo, dep))
                   for dep in edges[module] if dep.startswith("JainFirst.")})
    return inputs


def progress_root(repo):
    return repo / ".lean-physical-equation-dependency-progress-4b60"


def save_dependency_progress(ci, repo, run, module, record, identity):
    if module.startswith(PREFIX):
        raise ValueError("An owned root cannot enter the dependency progress cache")
    destination = progress_root(repo) / module
    temporary = destination.with_name(destination.name + ".pending")
    if temporary.exists():
        shutil.rmtree(temporary)
    temporary.mkdir(parents=True)
    stem = repo / ".lake/build/lib/lean" / Path(*module.split("."))
    require(set(record["outputs_sha256"]) == {str(stem) + suffix for suffix in SUFFIXES},
            "Fresh dependency progress lacks its complete six-artifact output set")
    for suffix in SUFFIXES:
        source = Path(str(stem) + suffix)
        os.link(source, temporary / ("module" + suffix))
    log = run / "logs" / ("dependency-" + module + ".log")
    shutil.copyfile(log, temporary / "compiler.log")
    envelope = {"schema": "physical-equation-original-fresh-dependency-progress-4b60/v1", "module": module,
                "identity": identity, "record": record,
                "source_commit": ci.output(["git", "rev-parse", "HEAD"], repo),
                "producer": {key: os.environ.get(key) for key in ("GITHUB_REPOSITORY", "GITHUB_RUN_ID",
                    "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_WORKFLOW_SHA", "GITHUB_EVENT_NAME")},
                "helper_sha256": ci.digest(HERE), "acceptance": "dependency-progress-only"}
    write_json(temporary / "original-receipt.json", envelope)
    if destination.exists():
        shutil.rmtree(destination)
    temporary.replace(destination)


def reuse_dependency_progress(ci, repo, env, module, edges, identity):
    require(not module.startswith(PREFIX), "Owned roots are always freshly compiled")
    directory = progress_root(repo) / module
    envelope_path = directory / "original-receipt.json"
    if not envelope_path.is_file():
        return None
    envelope = json.loads(envelope_path.read_text())
    record = envelope["record"]
    require(envelope["schema"] == "physical-equation-original-fresh-dependency-progress-4b60/v1"
            and envelope["module"] == module and record["module"] == module
            and envelope["identity"] == identity
            and envelope["producer"]["GITHUB_REPOSITORY"] == REPOSITORY
            and envelope["producer"]["GITHUB_EVENT_NAME"] == "push"
            and record["compiler_sha256"] == COMPILER_HASH
            and record["exit_code"] == 0 and record["inputs_stable"] is True
            and record["warningAsError"] is True,
            "Cached fresh dependency producer/compiler/status differs: " + module)
    inputs = dependency_input_snapshot(ci, repo, env, module, edges)
    require(inputs == record["inputs_sha256"], "Cached fresh dependency current sources/imports differ: " + module)
    require(digest(directory / "compiler.log") == record["log_sha256"],
            "Cached fresh dependency original compiler log differs: " + module)
    stem = repo / ".lake/build/lib/lean" / Path(*module.split("."))
    require(set(record["outputs_sha256"]) == {str(stem) + suffix for suffix in SUFFIXES},
            "Cached fresh dependency output domain differs: " + module)
    for suffix in SUFFIXES:
        source = directory / ("module" + suffix)
        require(source.is_file() and not source.is_symlink()
                and digest(source) == record["outputs_sha256"][str(stem) + suffix],
                "Cached fresh dependency original output differs: " + module)
        require(not Path(str(stem) + suffix).exists(), "Cached progress would overwrite an output")
    stem.parent.mkdir(parents=True, exist_ok=True)
    for suffix in SUFFIXES:
        os.link(directory / ("module" + suffix), Path(str(stem) + suffix))
    return {"original_receipt": str(envelope_path), "original_receipt_sha256": digest(envelope_path),
            "original_log": str(directory / "compiler.log"), "original_log_sha256": record["log_sha256"],
            "source_commit": envelope["source_commit"], "producer": envelope["producer"],
            "inputs_sha256": inputs, "outputs_sha256": record["outputs_sha256"],
            "qualification": "all-original-fresh-inputs-outputs-and-log-rehashed"}


def preserve_qualified_originals(state, module, qualification):
    """Retain admitted raw evidence byte-for-byte, independent of expiring caches."""
    destination = state / "provenance/qualified-originals" / safe_relative(module)
    destination.mkdir(parents=True, exist_ok=False)
    evidence = {}
    for kind, filename in (("receipt", "original-receipt.json"), ("log", "compiler.log")):
        source = Path(qualification["original_" + kind])
        expected = qualification["original_" + kind + "_sha256"]
        target = destination / filename
        shutil.copyfile(source, target)
        require(digest(source) == expected and digest(target) == expected,
                "Qualified original evidence changed while preserving: " + module + ": " + kind)
        evidence[kind] = {"path": target.relative_to(state).as_posix(),
                          "sha256": expected, "bytes": target.stat().st_size}
    return {**qualification, "preserved_original_evidence": evidence}


def fresh_dependency(ci, repo, run, env, module, edges):
    source = ci.module_source(repo, module)
    destination = repo / ".lake/build/lib/lean" / Path(*module.split("."))
    destination.parent.mkdir(parents=True, exist_ok=True)
    require(not any(destination.parent.glob(destination.name + ".*")),
            "Fresh dependency has an unexpected prior output: " + module)
    inputs = dependency_input_snapshot(ci, repo, env, module, edges)
    command = [env["LEAN"], "-j1", "-M10000", "-DwarningAsError=true",
               "-o", str(destination) + ".olean", "-i", str(destination) + ".ilean", str(source)]
    log = run / "logs" / ("dependency-" + module + ".log")
    started = time.time()
    code = ci.run_logged(command, repo, env, log)
    stable = all(Path(n).is_file() and ci.digest(Path(n)) == h for n, h in inputs.items())
    record = {"module": module, "command": command, "exit_code": code,
              "compiler_sha256": COMPILER_HASH, "warningAsError": True,
              "inputs_sha256": inputs, "inputs_stable": stable,
              "elapsed_seconds": time.time() - started, "log_sha256": ci.digest(log),
              "outputs_sha256": {str(p): ci.digest(p) for p in destination.parent.glob(destination.name + ".*") if p.is_file()},
              "acceptance": "fresh-dependency-compiler-progress-only"}
    write_json(run / "dependency-receipts" / (module + ".json"), record)
    require(code == 0 and stable, "Fresh dependency failed or changed inputs: " + module)
    return record


def run_check(args):
    repo, state = args.repo.resolve(), args.state.resolve()
    head = hosted_guard(repo)
    require(not state.exists(), "A fresh lane state directory is required")
    state.mkdir(parents=True)
    ci = load_ci(repo)
    identity = ci.identity(repo)
    require(identity["compiler_sha256"] == COMPILER_HASH, "Pinned compiler mismatch")
    contribution = args.contribution.resolve()
    require(contribution == (repo / CONTRIBUTION).resolve(), "Unexpected contribution manifest path")
    spec = json.loads(contribution.read_text())
    expected = validate_spec(spec)
    base = ci.output(["git", "merge-base", "HEAD", "origin/main"], repo)
    plan = ci.plan(repo, base=base, contribution=contribution)
    validate_plan_scope(plan)
    ci.write_json(state / "plan.json", plan)
    run = state / "runs" / str(time.time_ns())
    run.mkdir(parents=True)
    ci.write_json(run / "plan.json", plan)
    summary = {"schema": ci.SCHEMA, "identity": identity, "plan": plan,
               "source_commit": head, "started_unix": time.time(), "status": "running",
               "dependency_method": "original-receipt-qualified-legacy-checkpoint",
               "acceptance": "none"}
    ci.write_json(run / "summary.json", summary)
    ci.write_json(state / "latest.json", {"run": str(run), "status": "running"})
    status = 1
    try:
        edges, ordered = graph(repo, expected)
        require({m for m in ordered if m.startswith(PREFIX)} <= set(expected),
                "An owned implementation source is absent from the contribution manifest")
        sources = {m: ci.digest(ci.module_source(repo, m)) for m in ordered}
        write_json(state / "provenance/source-closure.json", {"source_commit": head, "roots": expected,
                   "imports": edges, "source_sha256": sources})
        # The standard ABI-keyed Actions cache supplies only package candidates.
        # Stock Lake below validates/materializes the external modules; no foreign
        # lane bootstrap or synthetic trace is used, and a cache miss builds them.
        write_json(state / "provenance/external-cache.json", {
            "abi_key": ci.abi_key(identity),
            "actions_cache_matched_key": os.environ.get("RESTORED_ACTIONS_CACHE_KEY", ""),
            "method": "standard-actions-cache-then-stock-lake-hydration",
            "acceptance": "external-dependency-candidates-only"})
        archive = fetch_archive(state)
        inventory, history = extract_verified(archive, state, set(ordered) - set(expected))
        env = compiler_environment(ci, repo, state, identity)
        external = sorted({m for deps in edges.values() for m in deps
                           if not m.startswith(("JainFirst.", "Init.", "Lean.", "Std.", "Lake."))
                           and m not in {"Init", "Lean", "Std", "Lake"}})
        # Stock Lake alone materializes external package artifacts from its compatible cache.
        for offset in range(0, len(external), 180):
            command = ["lake", "--no-ansi", "--wfail", "build"] + ["+" + m + ":olean" for m in external[offset:offset+180]]
            require(ci.run_logged(command, repo, env, run / "logs" / f"external-{offset:04}.log") == 0,
                    "External package hydration failed")
        built = repo / ".lake/build/lib/lean/JainFirst"
        require(not built.exists() or not any(built.rglob("*.olean")),
                "This isolated project namespace already has unqualified project outputs")
        qualification, fresh, rejected = {}, {}, {}
        for module in ordered:
            if module in expected:
                continue
            try:
                previous = reuse_dependency_progress(ci, repo, env, module, edges, identity)
            except ValueError as error:
                rejected[module + ":lane-progress"] = str(error)
            else:
                if previous is not None:
                    qualification[module] = preserve_qualified_originals(state, module, previous)
                    continue
            if module in inventory["accepted_modules"]:
                try:
                    original = qualify_one(ci, repo, history, module, inventory, edges)
                except ValueError as error:
                    rejected[module] = str(error)
                else:
                    qualification[module] = preserve_qualified_originals(state, module, original)
                    continue
            require(len(fresh) < 200, "Historical coverage leaves over 200 fresh dependencies; review recorded frontier")
            fresh[module] = fresh_dependency(ci, repo, run, env, module, edges)
            save_dependency_progress(ci, repo, run, module, fresh[module], identity)
            write_json(state / "provenance/dependency-progress.json", {
                "qualified": qualification, "fresh": sorted(fresh), "rejected_candidates": rejected,
                "acceptance": "dependency-progress-only"})
        write_json(state / "provenance/dependency-progress.json", {
            "qualified": qualification, "fresh": sorted(fresh), "rejected_candidates": rejected,
            "acceptance": "dependency-progress-only"})
        require(all(ci.digest(ci.module_source(repo, m)) == h for m, h in sources.items()),
                "A dependency source changed during qualification/replay")
        ci.check_sources(repo, plan)
        # This is the unchanged common fresh namespace, compiler invocation,
        # import/output hashing, warnings-as-errors and input-stability protocol.
        previous = os.environ.copy()
        try:
            os.environ.update(env)
            status = ci.strict_check(repo, state, state / "plan.json", run, 10000)
        finally:
            os.environ.clear()
            os.environ.update(previous)
        require(ci.identity(repo) == identity, "Compiler/configuration changed during checking")
        require(all(ci.digest(ci.module_source(repo, m)) == h for m, h in sources.items()),
                "A dependency source changed during owned checks")
        summary["status"] = "strict-roots-passed-review-required" if status == 0 else "failed"
        return status
    except BaseException as error:
        summary["status"] = "failed"
        summary["failure"] = str(error)
        print("SCOPED CHECK FAILED:", str(error), flush=True)
        raise
    finally:
        summary.update(finished_unix=time.time(), exit_code=status)
        ci.write_json(run / "summary.json", summary)
        ci.write_json(state / "latest.json", {"run": str(run), "status": summary["status"]})


def pack_evidence(args):
    repo, state, output = args.repo.resolve(), args.state.resolve(), args.output.resolve()
    ci = load_ci(repo)
    latest = json.loads((state / "latest.json").read_text())
    run = Path(latest["run"])
    require(run.parent == state / "runs", "Run is outside this lane")
    plan = json.loads((run / "plan.json").read_text())
    summary = json.loads((run / "summary.json").read_text())
    require(args.contribution.resolve() == (repo / CONTRIBUTION).resolve(),
            "Evidence manifest path differs from the original contribution")
    validate_spec(json.loads(args.contribution.resolve().read_text()))
    validate_plan_scope(plan)
    require(summary["source_commit"] == ci.output(["git", "rev-parse", "HEAD"], repo),
            "Evidence checkout differs from the original run source")
    ci.check_sources(repo, plan)
    files = {}
    for parent, prefix in ((run, "run"), (state / "provenance", "provenance")):
        if not parent.exists():
            continue
        for path in parent.rglob("*"):
            require(not path.is_symlink(), "Evidence contains a symlink")
            if path.is_file():
                files[prefix + "/" + path.relative_to(parent).as_posix()] = path
    for module in plan["roots"]:
        path = ci.module_source(repo, module)
        files["source/" + path.relative_to(repo).as_posix()] = path
    for name in (*CONFIGS, "tools/lean/ci.py", "tools/lean/lean_gate.py",
                 "tools/lean/continuation_physical_equation_check_4b60.py",
                 ".github/workflows/continuation-physical-equation-check-4b60.yml",
                 args.contribution.resolve().relative_to(repo).as_posix()):
        files["source/" + name] = repo / name
    require(sum(p.stat().st_size for p in files.values()) < 512 * 1024**2,
            "Bounded owned evidence exceeded 512 MiB")
    output.mkdir(parents=True, exist_ok=False)
    manifest = {"schema": "continuation-physical-equation-scoped-evidence-4b60/v1",
                "source_commit": ci.output(["git", "rev-parse", "HEAD"], repo),
                "identity": ci.identity(repo), "action": plan["action"],
                "owned_roots": plan["roots"], "audit_roots": plan["audits"],
                "producer": {k: os.environ.get(k) for k in ("GITHUB_REPOSITORY", "GITHUB_RUN_ID",
                    "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_WORKFLOW_SHA", "GITHUB_EVENT_NAME")},
                "build_status": latest["status"], "borrowed_dependency_bodies_included": False,
                "files": {n: {"sha256": ci.digest(p), "bytes": p.stat().st_size} for n, p in files.items()},
                "acceptance": "compiler-evidence-only-independent-contract-and-axiom-review-required"}
    ci.write_json(output / "manifest.json", manifest)
    with tarfile.open(output / "evidence.tar.gz", "w:gz", compresslevel=6) as tar:
        tar.add(output / "manifest.json", arcname="manifest.json", recursive=False)
        for name, path in files.items():
            tar.add(path, arcname=name, recursive=False)
            require(ci.digest(path) == manifest["files"][name]["sha256"], "Evidence changed during packing")
    archive = output / "evidence.tar.gz"
    require(archive.stat().st_size < 384 * 1024**2, "Evidence exceeds the tool transfer budget")
    (output / "evidence.sha256").write_text(ci.digest(archive) + "  evidence.tar.gz\n")
    print(json.dumps({"archive": str(archive), "bytes": archive.stat().st_size,
                      "sha256": ci.digest(archive), "build_status": latest["status"]}))


def self_test():
    # Validation fixtures only: no Lean outputs or compiler receipts are fabricated.
    valid = {"action": ACTION, "roots": list(IMPLEMENTATIONS), "audits": list(AUDITS)}
    require(validate_spec(valid) == OWNED_ROOTS, "Exact owned scope was rejected")
    invalid_specs = [
        {**valid, "action": "continuation-maps--breaking-smooth-recovery"},
        {**valid, "roots": valid["roots"][:-1]},
        {**valid, "roots": valid["roots"] + [valid["roots"][0]]},
        {**valid, "roots": valid["roots"] + ["JainFirst.Unconditional.Foreign.Main"]},
        {**valid, "audits": []},
        {**valid, "audits": [PREFIX + "Generic"]},
        {**valid, "diagnostic": True},
    ]
    for spec in invalid_specs:
        try:
            validate_spec(spec)
        except ValueError:
            continue
        raise AssertionError("Invalid contribution scope was accepted")
    plan = {"action": ACTION, "roots": OWNED_ROOTS, "audits": AUDITS}
    validate_plan_scope(plan)
    for key, value in (("roots", OWNED_ROOTS[:-1]), ("audits", []), ("action", None)):
        try:
            validate_plan_scope({**plan, key: value})
        except ValueError:
            continue
        raise AssertionError("Invalid fresh-check plan was accepted: " + key)
    for bad in ("/absolute", "../escape", "a/../../escape", "a\\escape", ""):
        try:
            safe_relative(bad)
        except ValueError:
            continue
        raise AssertionError("Unsafe path accepted: " + bad)
    require(logical_relative("/old/unit-vector-flows-lean/JainFirst/A.lean") == Path("JainFirst/A.lean"),
            "Logical source mapping changed")
    for bad in ("/old/other/A.lean", "/old/unit-vector-flows-lean/../../escape"):
        try:
            logical_relative(bad)
        except ValueError:
            continue
        raise AssertionError("Unsafe logical source accepted")
    artifact = {"id": ARTIFACT, "expired": False, "size_in_bytes": ZIP_BYTES,
                "digest": "sha256:" + ZIP_HASH,
                "workflow_run": {"id": PRODUCER_RUN, "head_sha": PRODUCER_HEAD}}
    run = {"id": PRODUCER_RUN, "head_sha": PRODUCER_HEAD, "run_attempt": 1,
           "conclusion": "success", "repository": {"full_name": REPOSITORY},
           "path": ".github/workflows/endpoint-caps-validation.yml"}
    validate_archive_provider(artifact, run)
    for key, value in (("expired", True), ("size_in_bytes", ZIP_BYTES + 1),
                       ("digest", "sha256:" + "0" * 64), ("id", ARTIFACT + 1),
                       ("workflow_run", {"id": PRODUCER_RUN, "head_sha": "0" * 40})):
        try:
            validate_archive_provider({**artifact, key: value}, run)
        except ValueError:
            continue
        raise AssertionError("Invalid original artifact accepted: " + key)
    for key, value in (("run_attempt", 2), ("conclusion", "failure"),
                       ("head_sha", "0" * 40), ("path", ".github/workflows/foreign.yml"),
                       ("repository", {"full_name": "other/repository"})):
        try:
            validate_archive_provider(artifact, {**run, key: value})
        except ValueError:
            continue
        raise AssertionError("Invalid original producer accepted: " + key)
    print("Exact five-root scope, original producer/artifact and unsafe-path rejection checks passed")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=("run", "pack", "self-test"))
    parser.add_argument("--repo", type=Path, default=Path.cwd())
    parser.add_argument("--state", type=Path, default=Path(".lean-ci-physical-equation-4b60"))
    parser.add_argument("--contribution", type=Path,
                        default=Path("ci/lean/contributions/continuation-physical-equation-20261209-4b60.json"))
    parser.add_argument("--output", type=Path, default=Path(".lean-ci-physical-equation-evidence-4b60"))
    args = parser.parse_args()
    if args.mode == "self-test":
        self_test()
    elif args.mode == "pack":
        pack_evidence(args)
    else:
        raise SystemExit(run_check(args))


if __name__ == "__main__":
    main()
