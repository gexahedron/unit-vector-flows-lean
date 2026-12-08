#!/usr/bin/env python3
"""Qualify the complete frozen dependency namespace under original replay policy.

The inherited resource recipes and recursive certificates retain the original
logical paths. Only the explicitly frozen dependency frontier may be freshly
compiled. That fresh route has its own disclosed strict recipe. It does not
rewrite inherited receipts or claim that Lake consumed nonexistent traces.
"""
from __future__ import annotations
import hashlib
import json
import math
import os
from pathlib import Path
import re
import shutil
import subprocess
import time
import checkpoint_transport as transport
import inventories
import original_receipts as legacy
from ci_common import BASE, REPO, BUILD, TOOLCHAIN, BINARY_SHA, SCRIPTS, SPEC, EVIDENCE, PARTS
from ci_common import guard, require, sha, blob, write_json, compiler_environment
from lean_build import initialize
from verify_imports import verify_exact_imports

FRESH = BUILD / "dependency-fresh"


def topo(nodes, selected):
    done, visiting, result = set(), set(), []
    def visit(module):
        if module in done or module not in selected:
            return
        require(module not in visiting, "Source import cycle: " + module)
        visiting.add(module)
        for dependency in nodes[module]["imports"]:
            visit(dependency)
        visiting.remove(module)
        done.add(module)
        result.append(module)
    for module in sorted(selected):
        visit(module)
    return result


def physical_parts(node):
    return legacy.outputs(node["output"])


def expected_inputs(node, sources, compiled):
    paths = [node["source"], *legacy.CONFIGS]
    missing = []
    for module in node["imports"]:
        source, output, _ = legacy.locate(module)
        if source is not None:
            paths += [source, *legacy.outputs(output)]
    values = {}
    for path in paths:
        key = str(path)
        if key in sources:
            values[key] = sources[key]
        elif key in compiled:
            values[key] = compiled[key]
        else:
            missing.append(key)
    return values, sorted(set(missing))


def live_inputs(node):
    paths = [node["source"], *legacy.CONFIGS]
    for module in node["imports"]:
        source, output, _ = legacy.locate(module)
        if source is not None:
            paths += [source, *legacy.outputs(output)]
    require(all(p.is_file() and not p.is_symlink() for p in paths), "Missing or linked direct compiler input")
    return {str(p): sha(p) for p in paths}


def source_dag(nodes):
    compiler = sha(TOOLCHAIN / "bin/lean")
    require(compiler == BINARY_SHA, "Compiler changed during source-DAG construction")
    rows = {}
    for module, node in sorted(nodes.items()):
        require(legacy.imports(node["source"]) == node["imports"], "Ordered import header changed")
        rows[module] = {"module": module, "source": str(node["source"]),
                        "source_sha256": sha(node["source"]), "root": str(node["root"]),
                        "packageConfiguration": legacy.package_configuration(node),
                        "packageOptions": legacy.package_options(module, node),
                        "imports": node["imports"]}
    builtins = {m for node in nodes.values() for m in node["imports"] if m not in nodes}
    require(all(legacy.locate(m)[0] is None for m in builtins), "Unresolved non-core source-DAG leaf")
    return {"schema": "f409-recursive-source-dag-inputs/v1", "source_commit": SPEC["source_commit"],
            "compiler_sha256": compiler, "root_configuration": {str(p): sha(p) for p in legacy.CONFIGS},
            "nodes": rows, "builtins": {m: {"builtin": m, "compiler": compiler} for m in sorted(builtins)},
            "certificate_schema": "recursive-source-dag-sha256-v1",
            "scope": "Ordered explicit source imports, including duplicates, exactly as the original certificate algorithm; actual Lean header parser is separately recorded."}


def certificate_current(module, node, receipt, affected):
    if module not in affected:
        return {"required": False, "current": True, "certificate": None}
    current = legacy.transitive_source_certificate(module)
    replay = receipt.get("sourceReplay", {}) if receipt else {}
    ok = legacy.source_replay_receipt_current(module, node, receipt or {})
    times = (replay.get("started_unix_time"), replay.get("finished_unix_time"))
    ok = bool(ok and all(type(t) in (int, float) and math.isfinite(t) and t > 0 for t in times)
              and times[0] <= times[1])
    return {"required": True, "current": ok, "certificate": current,
            "recorded": replay.get("after"), "kind": replay.get("kind")}


def check_original(module, node, inventory, request, affected):
    path = BUILD / "receipts" / (module + ".json")
    if not path.is_file():
        return None, {"present": False, "certificate": certificate_current(module, node, None, affected)}
    raw = path.read_bytes()
    q, history, imported = transport.check_receipt(module, raw, inventory, request)
    require(sha(path) == inventory["files"]["build/receipts/" + module + ".json"]["sha256"],
            "Original receipt differs from authenticated archive")
    require(q.get("verificationKind") is None and isinstance(q.get("warningAsError"), bool)
            and q["packageOptions"] == legacy.package_options(module, node)
            and q["packageConfiguration"] == legacy.package_configuration(node), "Original recipe/configuration malformed")
    budget = legacy.receipt_memory_mib(module, node, q)
    require(q["command"] == legacy.compiler_command(module, node, q["warningAsError"], budget)
            and q["cwd"] == str(REPO), "Original exact compiler recipe differs: " + module)
    for name in history:
        require((BASE / name).is_file() and not (BASE / name).is_symlink()
                and sha(BASE / name) == inventory["files"][name]["sha256"], "Original retry history bytes differ")
    if "memoryRetry" in q:
        _, embedded_receipt, embedded_log = legacy.retry_embedded_failure(module, node, q["memoryRetry"])
        for key, data in (("receipt", embedded_receipt), ("log", embedded_log)):
            require(Path(q["memoryRetry"]["history"][key]["path"]).read_bytes() == data,
                    "Preserved retry history differs from embedded original bytes")
    log = BUILD / "logs" / (module + ".log")
    require(log.is_file() and not log.is_symlink() and sha(log) == q["log_sha256"], "Original compiler log differs")
    report = {"present": True, "receipt_path": str(path), "receipt_sha256": sha(path),
              "receipt_export": "original-receipts/" + module + ".json", "log_path": str(log),
              "log_sha256": sha(log), "log_export": "original-logs/" + module + ".log",
              "original_memory_mib": budget, "recipe_valid": True,
              "certificate": certificate_current(module, node, q, affected),
              "imported_checkpoint_identities": imported, "retry_history": history}
    return q, report


def namespace_row(module, node, receipt, original, sources, compiled, fresh=False):
    inputs, missing = expected_inputs(node, sources, compiled)
    parts = {str(p): compiled.get(str(p)) for p in physical_parts(node)}
    input_current = receipt is not None and not missing and receipt["source_and_imports_after"] == inputs
    outputs_current = receipt is not None and None not in parts.values() and receipt["artifacts"] == parts
    cert = original["certificate"]
    valid = bool(input_current and outputs_current and cert["current"])
    return {"module": module, "source": str(node["source"]), "source_sha256": sources[str(node["source"])],
            "imports": node["imports"], "inputs": inputs, "missing_inputs": missing,
            "artifacts": parts, "receipt_kind": "current-run-fresh" if fresh else "authenticated-original",
            "source_and_imports_current": bool(input_current), "all_six_outputs_current": bool(outputs_current),
            "certificate_current": cert["current"], "valid": valid, "receipt": original}


def validate_external(nodes, source_map, compiled):
    bootstrap = json.loads((BUILD / "ci-bootstrap/provenance.json").read_text())
    current_path = BUILD / "ci-bootstrap/external-artifacts.json"
    require(bootstrap["status"] == "ready" and bootstrap["external_proof_build_fallback"] is False
            and bootstrap["sources_and_configurations_unchanged"] is True
            and bootstrap["compiler"]["lean_sha256"] == BINARY_SHA
            and sha(current_path) == bootstrap["external_artifact_inventory_sha256"], "External cache bootstrap is unqualified")
    current = json.loads(current_path.read_text())
    old = json.loads((EVIDENCE / "raw-checkpoint/original-ci-bootstrap-external-artifacts.json").read_text())
    old_provenance = json.loads((EVIDENCE / "raw-checkpoint/original-ci-bootstrap-provenance.json").read_text())
    require(old_provenance["status"] == "ready"
            and sha(EVIDENCE / "raw-checkpoint/original-ci-bootstrap-external-artifacts.json")
            == old_provenance["external_artifact_inventory_sha256"], "Original external evidence is unqualified")
    selected = {m for m, n in nodes.items() if n["root"] != REPO}
    require(set(current) == selected, "Current external cache inventory differs from exact source closure")
    matched, new = [], []
    for module in sorted(selected):
        node, row = nodes[module], current[module]
        require(row["source_sha256"] == source_map[str(node["source"])], "External source differs from bootstrap")
        for suffix, path in zip(PARTS, physical_parts(node)):
            item = row["artifacts"][suffix]
            require(path.is_file() and not path.is_symlink() and item["path"] == str(path)
                    and compiled.get(str(path)) == item["sha256"] and path.stat().st_size == item["bytes"],
                    "External physical six-part identity differs: " + module)
        if module in old:
            require(old[module] == row, "Current external output differs from authenticated original six-part inventory: " + module)
            matched.append(module)
        else:
            new.append(module)
    # New official-cache leaves can be present only in the independently frozen
    # revised source closure. They receive no claim of original receipt reuse.
    return {"status": "pinned-official-six-part-cache-qualified", "module_count": len(selected),
            "original_exact_matches": matched, "new_pinned_official_cache_modules": new,
            "current_inventory_sha256": sha(current_path), "bootstrap_sha256": sha(BUILD / "ci-bootstrap/provenance.json")}


def fresh_compile(module, node, start_source, start_controls, admission):
    require(inventories.source_inputs() == start_source and inventories.control_inputs() == start_controls,
            "Source or executed control changed before dependency compilation")
    require(module in SPEC["source_replay"]["allowed_frontier"], "Dependency compilation exceeds frozen frontier")
    available = next(int(line.split()[1]) // 1024 for line in Path("/proc/meminfo").read_text().splitlines()
                     if line.startswith("MemAvailable:"))
    require(available >= SPEC["minimum_available_memory_mib"], "Insufficient isolated compiler memory admission")
    for path in physical_parts(node):
        require(not path.is_symlink(), "Refusing linked dependency output")
        if path.exists():
            path.unlink()
    node["output"].parent.mkdir(parents=True, exist_ok=True)
    before = live_inputs(node)
    cert_before = legacy.transitive_source_certificate(module)
    env = compiler_environment()
    environment_sha = hashlib.sha256(json.dumps(env, sort_keys=True, separators=(",", ":")).encode()).hexdigest()
    command = legacy.compiler_command(module, node, True, SPEC["fresh_memory_mib"])
    log = FRESH / "logs" / (module + ".log")
    log.parent.mkdir(parents=True, exist_ok=True)
    started = time.time()
    record = {"module": module, "command": command, "cwd": str(REPO), "started_unix_time": started,
              "precompile_admission_sha256": admission, "available_memory_mib": available,
              "environment_sha256": environment_sha, "status": "running"}
    write_json(FRESH / "active.json", record)
    print("[dependency fresh] " + module, flush=True)
    with log.open("xb") as output:
        result = subprocess.run(command, cwd=REPO, env=env, stdout=output, stderr=subprocess.STDOUT)
    finished = time.time()
    after = live_inputs(node)
    cert_after = legacy.transitive_source_certificate(module)
    artifacts = {str(p): sha(p) for p in physical_parts(node) if p.is_file() and not p.is_symlink()}
    replay = {"kind": "fresh-compiler", "strictInvocation": True, "before": cert_before, "after": cert_after,
              "started_unix_time": started, "finished_unix_time": time.time()}
    ci = {k: os.environ.get(k) for k in ("GITHUB_REPOSITORY", "GITHUB_SHA", "GITHUB_WORKFLOW_SHA", "GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT")}
    ci.update(started_unix_time=started, finished_unix_time=finished)
    q = {"schema": "f409-strict-dependency-replay-receipt/v1", "module": module, "command": command,
         "cwd": str(REPO), "source_and_imports_before": before, "source_and_imports_after": after,
         "stable": before == after and cert_before == cert_after and sha(TOOLCHAIN / "bin/lean") == BINARY_SHA,
         "exit_code": result.returncode, "seconds": finished - started, "warningAsError": True,
         "packageOptions": legacy.package_options(module, node), "packageConfiguration": legacy.package_configuration(node),
         "environment_sha256": environment_sha, "artifacts": artifacts,
         "all_six_artifacts": len(artifacts) == 6, "log_sha256": sha(log),
         "compilerDistribution": {"release": "v4.36.0", "lean_binary_sha256": BINARY_SHA},
         "sourceReplay": replay, "ciExecution": ci,
         "admission": {"precompile_gate_sha256": admission, "other_workers": 0, "available_memory_mib": available},
         "recipe_scope": "Explicit new current-run strict 10000 MiB recipe; not an inherited-recipe substitution"}
    path = FRESH / "receipts" / (module + ".json")
    write_json(path, q)
    record.update(status="passed" if result.returncode == 0 and q["stable"] and q["all_six_artifacts"] else "failed",
                  finished_unix_time=finished, receipt_path=str(path), receipt_sha256=sha(path))
    write_json(FRESH / "active.json", record)
    require(result.returncode == 0 and q["stable"] and q["all_six_artifacts"],
            "Fresh dependency compilation failed or changed inputs: " + module)
    require(inventories.source_inputs() == start_source and inventories.control_inputs() == start_controls,
            "Source or executed control changed during dependency compilation")
    return q, {"present": True, "receipt_path": str(path), "receipt_sha256": sha(path),
               "receipt_export": "dependency-receipts/" + module + ".json", "log_path": str(log),
               "log_sha256": sha(log), "log_export": "dependency-logs/" + module + ".log",
               "recipe_valid": True, "fresh_memory_mib": SPEC["fresh_memory_mib"],
               "certificate": {"required": module in SPEC["source_replay"]["affected"], "current": True,
                               "certificate": cert_after, "recorded": cert_after, "kind": "fresh-compiler"}}


def main():
    guard()
    require(not FRESH.exists(), "Refusing an existing bounded fresh-dependency run")
    initialize()
    nodes = legacy.closure(SPEC["targets"])
    project = {m for m, n in nodes.items() if n["root"] == REPO}
    dependencies = set(SPEC["dependencies"])
    require(project == dependencies | set(SPEC["targets"]), "Frozen project closure differs from actual source graph")
    for module, row in SPEC["dependencies"].items():
        require(sha(nodes[module]["source"]) == row["sha256"] and blob(nodes[module]["source"]) == row["git_blob"],
                "Frozen dependency source differs: " + module)
        require(sorted({d for d in nodes[module]["imports"] if d in project}) == row["project_imports"],
                "Frozen dependency graph differs: " + module)
    verify_exact_imports(legacy, nodes)
    affected = legacy.configure_source_replay(nodes) & dependencies
    frozen = SPEC["source_replay"]
    mandatory, allowed = set(frozen["mandatory"]), set(frozen["allowed_frontier"])
    require(affected == set(frozen["affected"]) and mandatory <= allowed <= dependencies,
            "Frozen replay-policy frontier differs")
    descendants = set(mandatory)
    for module in topo(nodes, dependencies):
        if any(d in descendants for d in nodes[module]["imports"]):
            descendants.add(module)
    require(descendants == allowed, "Allowed replay frontier is not exactly the mandatory descendant closure")
    project_library = REPO / ".lake/build/lib/lean"
    permitted_outputs = {str(p) for m in dependencies for p in physical_parts(nodes[m])}
    actual_project_outputs = {str(p) for p in (project_library / "JainFirst").rglob("*") if p.is_file()}
    actual_project_outputs.update(str(p) for p in project_library.glob("JainFirst.*") if p.is_file())
    require(actual_project_outputs <= permitted_outputs, "Active project namespace contains an unqualified or owned output")
    dag_start = source_dag(nodes)
    write_json(EVIDENCE / "source-dag-start.json", dag_start)
    initial, identities = inventories.record_phase("raw-start")
    sources, compiled = initial["source_inputs"], dict(initial["compiled_inputs"])
    controls = initial["control_inputs"]
    external = validate_external(nodes, sources, compiled)
    inventory = json.loads((EVIDENCE / "raw-checkpoint/original-inventory.json").read_text())
    request = {"sources": SPEC["dependencies"], "configuration": {
        k: {"path": k, "sha256": v} for k, v in SPEC["configuration_files"].items()}}
    originals, records, rows = {}, {}, {}
    for module in topo(nodes, dependencies):
        q, report = check_original(module, nodes[module], inventory, request, affected)
        originals[module], records[module] = q, report
        rows[module] = namespace_row(module, nodes[module], q, report, sources, compiled)
    write_json(EVIDENCE / "historical-recipe-classifications.json",
               legacy.historical_recipe_authority.report())
    invalid = sorted(m for m, row in rows.items() if not row["valid"])
    outside = sorted(set(invalid) - allowed)
    require(not outside, "Unqualified inherited dependencies outside frozen frontier: " + repr(outside))
    require(all(records[m]["certificate"]["current"] for m in affected - allowed),
            "Inherited recursive certificate outside replay frontier is not current")
    # Rehash the entire namespace at the end of admission, before any dependency
    # invocation. No successful receipt classification relies on moving inputs.
    require(inventories.source_inputs() == sources and inventories.compiled_inputs() == compiled
            and inventories.control_inputs() == controls, "Namespace moved during precompile admission")
    admission = {"schema": "f409-base-raw-namespace-start/v1", "source_commit": SPEC["source_commit"],
                 "status": "admitted-bounded-dependency-replay", "admitted_unix_time": time.time(),
                 "dependency_roots": sorted(dependencies), "owned_roots_excluded": SPEC["targets"],
                 "input_inventory_sha256": identities, "source_dag_sha256": sha(EVIDENCE / "source-dag-start.json"),
                 "policy_sha256": frozen["policy_sha256"], "affected": sorted(affected),
                 "mandatory_fresh": sorted(mandatory), "allowed_frontier": sorted(allowed),
                 "invalid_within_frontier": invalid, "invalid_outside_frontier": outside,
                 "inherited_certificates_outside_frontier_current": True,
                 "modules": rows, "external": external, "acceptance": "Precompile admission only"}
    write_json(EVIDENCE / "raw-namespace-start.json", admission)
    admission_sha = sha(EVIDENCE / "raw-namespace-start.json")
    replay = {"schema": "f409-dependency-replay/v1", "source_commit": SPEC["source_commit"],
              "precompile_gate_sha256": admission_sha, "started_unix_time": time.time(),
              "mandatory_fresh": sorted(mandatory), "allowed_frontier": sorted(allowed), "rebuilt": [],
              "records": {}, "status": "running"}
    write_json(EVIDENCE / "dependency-replay.json", replay)
    try:
        for module in topo(nodes, dependencies):
            q, report = originals[module], records[module]
            current = namespace_row(module, nodes[module], q, report, sources, compiled)
            if module in mandatory or not current["valid"]:
                require(module in allowed, "Changed dependency propagated beyond frozen rebuild frontier")
                q, report = fresh_compile(module, nodes[module], sources, controls, admission_sha)
                originals[module], records[module] = q, report
                compiled.update(q["artifacts"])
                replay["rebuilt"].append(module)
                replay["records"][module] = report
                write_json(EVIDENCE / "dependency-replay.json", replay)
        final_values, final_ids = inventories.record_phase("raw-final")
        require(final_values["source_inputs"] == sources and final_values["control_inputs"] == controls,
                "Source or controls changed across dependency replay")
        require(final_values["compiled_inputs"] == compiled, "Unrecorded compiled output changed during bounded replay")
        require(mandatory <= set(replay["rebuilt"]) <= allowed, "Current-run replay inventory differs")
        final_dag = source_dag(nodes)
        require(final_dag == dag_start, "Recursive source DAG changed during replay")
        write_json(EVIDENCE / "source-dag-final.json", final_dag)
        final_rows = {}
        for module in topo(nodes, dependencies):
            q, report = originals[module], records[module]
            if module not in replay["rebuilt"]:
                report["certificate"] = certificate_current(module, nodes[module], q, affected)
            else:
                require(q["sourceReplay"]["after"] == legacy.transitive_source_certificate(module),
                        "Fresh source certificate is not current at completion")
            row = namespace_row(module, nodes[module], q, report, sources, compiled, module in replay["rebuilt"])
            require(row["valid"], "Dependency is not qualified at completion: " + module)
            final_rows[module] = row
        final = {"schema": "f409-base-raw-namespace-final/v1", "source_commit": SPEC["source_commit"],
                 "status": "dependency-namespace-qualified", "finished_unix_time": time.time(),
                 "precompile_gate_sha256": admission_sha, "input_inventory_sha256": final_ids,
                 "source_dag_sha256": sha(EVIDENCE / "source-dag-final.json"), "modules": final_rows,
                 "missing": [], "invalid": [], "unstable": [], "all_affected_certificates_current": True}
        write_json(EVIDENCE / "raw-namespace-final.json", final)
        replay.update(status="bounded-dependency-replay-passed", finished_unix_time=time.time(),
                      final_namespace_sha256=sha(EVIDENCE / "raw-namespace-final.json"))
        write_json(EVIDENCE / "dependency-replay.json", replay)
        summary = {"schema": "f409-base-raw-namespace-qualification/v1", "source_commit": SPEC["source_commit"],
                   "status": "dependency-namespace-qualified", "dependency_roots": sorted(dependencies),
                   "owned_roots": SPEC["targets"], "control_driver": SPEC["control_driver"],
                   "compiler_sha256": BINARY_SHA, "configuration": SPEC["configuration_files"],
                   "policy_sha256": frozen["policy_sha256"], "affected": sorted(affected),
                   "mandatory_fresh": sorted(mandatory), "allowed_frontier": sorted(allowed),
                   "rebuilt": replay["rebuilt"], "adopted": sorted(dependencies - set(replay["rebuilt"])),
                   "precompile_gate_sha256": admission_sha,
                   "final_namespace_sha256": sha(EVIDENCE / "raw-namespace-final.json"),
                   "dependency_replay_sha256": sha(EVIDENCE / "dependency-replay.json"),
                   "source_dag_start_sha256": sha(EVIDENCE / "source-dag-start.json"),
                   "source_dag_final_sha256": sha(EVIDENCE / "source-dag-final.json"),
                   "missing": [], "invalid": [], "unstable": [],
                   "acceptance": "Qualified dependency namespace only; no Lake incremental-build claim and no mathematical acceptance"}
        write_json(EVIDENCE / "raw-namespace.json", summary)
    except BaseException as error:
        replay.update(status="failed", error=str(error), finished_unix_time=time.time())
        write_json(EVIDENCE / "dependency-replay.json", replay)
        raise
    print(f"Qualified {len(dependencies)} dependency modules; freshly rebuilt {len(replay['rebuilt'])}", flush=True)


if __name__ == "__main__":
    main()
