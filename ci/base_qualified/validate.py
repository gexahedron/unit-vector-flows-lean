#!/usr/bin/env python3
"""Fresh original-action roots using an explicitly external, unchanged common worker.

Prerequisite: authenticated and fully qualified raw dependency namespace.
No call to common build/restore/pack is made, and no incremental-build status is
manufactured. This wrapper preserves the reviewed single namespace lifetime,
owned import identity review, complete stability checks, Audit and Consumer.
"""
from __future__ import annotations
import json
import os
from pathlib import Path
import shutil
import time
import common_ci as ci
import inventories
from ci_common import REPO, BUILD, EVIDENCE, SPEC, TOOLCHAIN, PARTS, BINARY_SHA, guard, require, sha, write_json
from ci_common import compiler_environment

STATE = REPO / ".lean-ci"
OUTPUT_SUFFIXES = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")


def review_receipts(records, private, run, roots):
    by_module = {record["module"]: record for record in records}
    require(set(by_module) == set(roots) and len(by_module) == len(records), "Fresh receipt inventory differs from owned scope")
    details = {}
    for module, record in by_module.items():
        if record["status"] != "passed":
            continue
        stem = private / Path(*module.split("."))
        for suffix in OUTPUT_SUFFIXES:
            artifact = Path(str(stem) + suffix)
            require(artifact.is_file() and not artifact.is_symlink(), "Passed owned root lacks physical fresh output")
            require(record["outputs_sha256"].get(str(artifact.relative_to(run))) == sha(artifact), "Owned output receipt mismatch")
        dependencies = {}
        for name, recorded_hash in record["imports_sha256"].items():
            path = Path(name)
            path = (path if path.is_absolute() else REPO / path).resolve()
            require(sha(path) == recorded_hash, "Compiler dependency changed after receipt")
            if not str(path).endswith(".olean"):
                continue
            for owner in roots:
                relative = str(Path(*owner.split("."))) + ".olean"
                if str(path).endswith("/" + relative):
                    expected = private / relative
                    prior = by_module[owner]
                    require(path == expected and prior["status"] == "passed"
                            and prior["outputs_sha256"].get(str(expected.relative_to(run))) == recorded_hash,
                            "Owned import did not use its exact fresh physical output")
            stem_name, companions = str(path)[:-len(".olean")], {}
            for suffix in OUTPUT_SUFFIXES:
                companion = Path(stem_name + suffix)
                if str(path).startswith(str(REPO) + "/"):
                    require(companion.is_file() and not companion.is_symlink(), "Project/package import lacks physical six-part output")
                companions[suffix] = ({"path": str(companion), "sha256": sha(companion),
                                       "bytes": companion.stat().st_size} if companion.is_file() else None)
            dependencies[str(path)] = companions
        details[module] = dependencies
    return details


def strict_with_receipt_review(value, plan_path, run):
    with ci.fresh_project_namespace(REPO, run, value["roots"]) as borrowed:
        provenance = {"owned_roots": value["roots"], "borrowed": borrowed,
                      "inputs_stable": None, "acceptance": "dependency-progress-only"}
        ci.write_json(run / "strict-inherited.json", provenance)
        code = ci._strict_check_seeded(REPO, STATE, plan_path, run, SPEC["fresh_memory_mib"])
        stable = all(Path(v["source"]).is_file() and sha(v["source"]) == v["sha256"]
                     and Path(p).is_file() and sha(p) == v["sha256"] for p, v in borrowed.items())
        provenance["inputs_stable"] = stable
        ci.write_json(run / "strict-inherited.json", provenance)
        records = json.loads((run / "strict-results.json").read_text())["records"]
        companions = review_receipts(records, run / "strict", run, value["roots"])
        write_json(EVIDENCE / "dependency-companions.json", {"source_commit": SPEC["source_commit"],
                   "required_output_parts": OUTPUT_SUFFIXES, "modules": companions})
        return code if stable else 1


def main():
    guard()
    environment = compiler_environment()
    # An isolated sequential worker uses the exact native compiler, with the
    # resource and warning flags supplied by the unchanged common strict worker.
    os.environ.clear()
    os.environ.update(environment)
    prerequisite = json.loads((EVIDENCE / "raw-namespace.json").read_text())
    require(prerequisite["schema"] == "f409-base-raw-namespace-qualification/v1"
            and prerequisite["status"] == "dependency-namespace-qualified"
            and prerequisite["source_commit"] == SPEC["source_commit"], "Qualified prerequisite missing")
    for file, key in (("raw-namespace-start.json", "precompile_gate_sha256"),
                      ("raw-namespace-final.json", "final_namespace_sha256"),
                      ("dependency-replay.json", "dependency_replay_sha256"),
                      ("source-dag-final.json", "source_dag_final_sha256")):
        require(sha(EVIDENCE / file) == prerequisite[key], "Qualified prerequisite evidence changed")
    require(set(prerequisite["dependency_roots"]) == set(SPEC["dependencies"])
            and prerequisite["control_driver"] == SPEC["control_driver"]
            and prerequisite["compiler_sha256"] == BINARY_SHA
            and prerequisite["configuration"] == SPEC["configuration_files"]
            and not any(prerequisite[k] for k in ("missing", "invalid", "unstable")), "Prerequisite scope/identity differs")
    prior = json.loads((EVIDENCE / "raw-namespace-final.json").read_text())
    before = {key: json.loads((EVIDENCE / f"raw-final-{key}.json").read_text())
              for key in ("source_inputs", "compiled_inputs", "control_inputs")}
    for key in before:
        require(sha(EVIDENCE / f"raw-final-{key}.json") == prior["input_inventory_sha256"][key],
                "Qualified final inventory hash changed")
    require(inventories.source_inputs() == before["source_inputs"]
            and inventories.compiled_inputs() == before["compiled_inputs"]
            and inventories.control_inputs() == before["control_inputs"], "Namespace changed before owned fresh phase")
    value = ci.plan(REPO, contribution=REPO / SPEC["manifest"])
    require(value["source_commit"] == SPEC["source_commit"] and value["action"] == SPEC["action"]
            and set(value["roots"]) == set(SPEC["targets"])
            and set(value["audits"]) == {SPEC["audit_module"], SPEC["consumer_module"]}, "Original action plan differs")
    value["roots"] = [m for m in value["roots"] if m != SPEC["consumer_module"]] + [SPEC["consumer_module"]]
    write_json(EVIDENCE / "scope.json", {"source_commit": SPEC["source_commit"], "contribution": SPEC["manifest"],
               "contribution_sha256": sha(REPO / SPEC["manifest"]), "plan": value})
    STATE.mkdir(exist_ok=True)
    plan_path = STATE / "plan.json"
    ci.write_json(plan_path, value)
    run = STATE / "runs" / ("qualified-f409-" + os.environ["GITHUB_RUN_ID"] + "-" + os.environ["GITHUB_RUN_ATTEMPT"])
    run.mkdir(parents=True, exist_ok=False)
    write_json(BUILD / "fresh-run.json", {"run": str(run), "plan": str(plan_path),
               "prerequisite": "dependency-namespace-qualified"})
    ci.write_json(run / "plan.json", value)
    identity = ci.identity(REPO)
    require(identity["compiler_sha256"] == BINARY_SHA and identity["configuration"] == SPEC["configuration_files"],
            "Common worker compiler/configuration identity differs")
    inventories.shards("source-inputs", before["source_inputs"])
    inventories.shards("compiled-inputs", before["compiled_inputs"])
    write_json(EVIDENCE / "control-inputs-before.json", before["control_inputs"])
    available = next(int(line.split()[1]) // 1024 for line in Path("/proc/meminfo").read_text().splitlines()
                     if line.startswith("MemAvailable:"))
    require(available >= SPEC["minimum_available_memory_mib"], "Insufficient isolated fresh-root memory admission")
    result = {"source_commit": SPEC["source_commit"], "compiler_identity": identity,
              "search_paths": list(map(str, inventories.search_paths())), "memory_mib": SPEC["fresh_memory_mib"],
              "required_roots": value["roots"], "started_unix": time.time(), "acceptance": "none", "status": "running",
              "prerequisite_status": "dependency-namespace-qualified", "raw_namespace_sha256": sha(EVIDENCE / "raw-namespace.json"),
              "executed_control_driver": SPEC["control_driver"], "available_memory_mib": available}
    write_json(EVIDENCE / "fresh-summary.json", result)
    run_summary = {"schema": ci.SCHEMA, "identity": identity, "plan": value, "started_unix": result["started_unix"],
                   "status": "qualified-dependencies-owned-fresh-running", "acceptance": "none",
                   "prerequisite_status": "dependency-namespace-qualified", "raw_namespace_sha256": result["raw_namespace_sha256"]}
    write_json(run / "summary.json", run_summary)
    code = 1
    try:
        code = strict_with_receipt_review(value, plan_path, run)
        after, ids = inventories.record_phase("fresh-final")
        stable = after == before and ci.identity(REPO) == identity
        result["all_source_and_compiled_inputs_stable"] = stable
        result["final_input_inventory_sha256"] = ids
        if not stable:
            code = 1
        records = json.loads((run / "strict-results.json").read_text())["records"]
        require(records[-1]["module"] == SPEC["consumer_module"], "Independent Consumer did not execute last")
        require(any(r["module"] == SPEC["audit_module"] for r in records), "Exhaustive Audit omitted")
        result["status"] = "fresh-compiler-pass-review-required" if code == 0 else "failed"
        return code
    except BaseException as error:
        code = 1
        result.update(status="failed", error=str(error))
        raise
    finally:
        result.update(finished_unix=time.time(), exit_code=code)
        if result["status"] == "running":
            result["status"] = "interrupted-or-invalidated"
        write_json(EVIDENCE / "fresh-summary.json", result)
        run_summary.update(status="strict-roots-passed-review-required" if code == 0 else "failed",
                           finished_unix=time.time(), exit_code=code)
        write_json(run / "summary.json", run_summary)


if __name__ == "__main__":
    raise SystemExit(main())
