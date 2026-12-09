#!/usr/bin/env python3
"""Verify the scoped fresh run and exhaustive moving-label audit transcript.

This verifies executable evidence; it does not replace independent review of
the original mathematical contract. Dependency admission is performed by the
source-qualified launcher whose exact hash is recorded with the run.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re
import subprocess

ACTION = "capped-weights--continuation-moving-track-labels"
PREFIX = "JainFirst.Unconditional.ContinuationMovingCoefficientLabels."
IMPLEMENTATIONS = [PREFIX + name for name in ("Geometry", "NativeView", "OriginalContract")]
AUDIT = PREFIX + "Audit"
ROOTS = IMPLEMENTATIONS + [AUDIT]
STD3 = {"propext", "Classical.choice", "Quot.sound"}
COMPILER = "db7f559d05795e7af52e42bc966c90240a39dcb9712161c54c97afa546e20c00"
FACETS = {".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig"}
MARKER = re.compile(r"CONTINUATION_MOVING_LABELS_(PUBLIC|CONTRACT|AXIOMS|ORIGIN|TOTAL) (\{.*\})$")


def sha(path: Path) -> str:
    value = hashlib.sha256()
    with path.open("rb") as stream:
        for chunk in iter(lambda: stream.read(1024 * 1024), b""):
            value.update(chunk)
    return value.hexdigest()


def read(path: Path):
    return json.loads(path.read_text())


def require(condition, message: str):
    if not condition:
        raise ValueError(message)


def unique(rows, key):
    result = {}
    for row in rows:
        name = row[key]
        require(name not in result, "Duplicate transcript entry: " + name)
        result[name] = row
    return result


def verify(repo: Path, build: Path, run: Path) -> dict:
    plan = read(run / "plan.json")
    invocation = read(run / "invocation.json")
    strict = read(run / "strict-results.json")
    inherited = read(run / "strict-inherited.json")
    require(plan["action"] == ACTION and plan["whole_project"] is False, "Wrong contribution plan")
    require(set(plan["roots"]) == set(ROOTS) and len(plan["roots"]) == 4, "Wrong fresh roots")
    require(plan["audits"] == [AUDIT], "Wrong audit root")
    require(invocation["exit_code"] == 0 and invocation["status"] == "finished", "Fresh gate did not pass")
    require(invocation["compiler_sha256"] == COMPILER, "Unexpected compiler")
    require(invocation["transitive_sources_configuration_compiler_stable"] is True,
            "Transitive sources, configuration or compiler changed during the gate")
    require(invocation["transitive_source_sha256_before"] == invocation["transitive_source_sha256_after"],
            "Transitive source inventories disagree")
    require(invocation["configuration_sha256"] == invocation["configuration_sha256_after"],
            "Before/after configuration inventories disagree")
    require(invocation["harness_stable"] is True,
            "The qualification or fresh-check launcher changed during the gate")
    require(invocation["harness_sha256"] == invocation["harness_sha256_after"],
            "Before/after harness inventories disagree")
    require(set(invocation["harness_sha256"]) ==
            {"run_common_fresh.py", "qualified_build.py", "import_parser.py"},
            "Unexpected qualification/fresh-check harness scope")
    for path, digest in invocation["harness_sha256"].items():
        require(sha(build / path) == digest, "Checked harness changed: " + path)
    require(invocation["plan_sha256"] == sha(run / "plan.json"), "Plan changed after invocation")
    require(invocation["qualification_sha256"] == sha(build / "qualification.json"), "Qualification changed")
    require(invocation["ci_sha256"] == sha(repo / "tools/lean/ci.py"), "Common checker changed")
    require(invocation["gate_sha256"] == sha(repo / "tools/lean/lean_gate.py"), "Common worker gate changed")
    for path, digest in invocation["configuration_sha256"].items():
        require(sha(repo / path) == digest, "Configuration mismatch: " + path)
    require(inherited["inputs_stable"] is True, "Borrowed inputs were unstable")
    require(set(inherited["owned_roots"]) == set(ROOTS), "Wrong owned-output exclusion")
    owned_stems = [Path(*module.split(".")) for module in ROOTS]
    for target, row in inherited["borrowed"].items():
        target_path = Path(target)
        relative = (target_path.parent.resolve() / target_path.name).relative_to(
            (run / "strict").resolve())
        require(not any(relative.parent == stem.parent and relative.name.startswith(stem.name + ".")
                        for stem in owned_stems), "An owned output was borrowed: " + target)
        require(sha(Path(row["source"])) == row["sha256"], "Borrowed dependency changed: " + target)

    records = unique(strict["records"], "module")
    require(set(records) == set(ROOTS), "Incomplete fresh result inventory")
    outputs = {}
    for module, record in records.items():
        require(record["status"] == "passed" and record["exit_code"] == 0,
                "Fresh root failed: " + module)
        require(record["inputs_stable"] is True and record["compiler_sha256"] == COMPILER,
                "Unstable or wrong-compiler root: " + module)
        command = record["compiler_command"]
        require("-DwarningAsError=true" in command and "-j1" in command,
                "Missing strict compiler options: " + module)
        require(sha(Path(command[0])) == COMPILER, "Compiler executable changed")
        source = Path(*module.split(".")).with_suffix(".lean")
        digest = sha(repo / source)
        require(digest == plan["source_sha256"][module] == record["source_sha256"],
                "Root source mismatch: " + module)
        committed = subprocess.check_output(
            ["git", "show", plan["source_commit"] + ":" + source.as_posix()], cwd=repo)
        require(hashlib.sha256(committed).hexdigest() == digest,
                "Root is not the claimed durable source commit: " + module)
        log = run / "logs" / (module + ".log")
        require(sha(log) == record["log_sha256"], "Compiler log mismatch: " + module)
        stem = "strict/" + module.replace(".", "/")
        require(set(record["outputs_sha256"]) == {stem + suffix for suffix in FACETS},
                "Incomplete or unexpected output companions: " + module)
        for path, expected in record["outputs_sha256"].items():
            require(sha(run / path) == expected, "Fresh artifact mismatch: " + path)
            outputs[path] = expected
        for path, expected in record["imports_sha256"].items():
            actual = Path(path)
            # The common gate removes its temporary borrowed hard links after
            # checking them. Resolve those entries through its complete ledger.
            if not actual.is_file():
                require(path in inherited["borrowed"], "Unresolved checked import: " + path)
                actual = Path(inherited["borrowed"][path]["source"])
            require(sha(actual) == expected, "Checked import mismatch: " + path)

    expected_file = repo / "docs/validation/continuation-moving-labels-b376/audit-expected-heads.json"
    expected = read(expected_file)
    require(expected["origins"] == IMPLEMENTATIONS and set(expected["allowed_axioms"]) == STD3,
            "Wrong expected audit scope")
    required = unique(expected["required"], "name")
    require(len(required) == 34, "Required public-head count changed")
    rows = {kind: [] for kind in ("PUBLIC", "CONTRACT", "AXIOMS", "ORIGIN", "TOTAL")}
    audit_log = run / "logs" / (AUDIT + ".log")
    for line in audit_log.read_text().splitlines():
        match = MARKER.search(line)
        if match:
            rows[match[1]].append(json.loads(match[2]))
    public = unique(rows["PUBLIC"], "name")
    contracts = unique(rows["CONTRACT"], "name")
    declarations = unique(rows["AXIOMS"], "name")
    origins = unique(rows["ORIGIN"], "module")
    require(set(public) == set(required), "Incomplete required public transcript")
    require(set(origins) == set(IMPLEMENTATIONS), "Incomplete actual-origin transcript")
    require(set(contracts) == {name for name, row in required.items() if row["kind"] == "definition"},
            "Incomplete coefficient-definition body transcript")
    for name, required_row in required.items():
        row = public[name]
        require(row["module"] == required_row["origin"] and row["kind"] == required_row["kind"],
                "Wrong actual type origin/kind: " + name)
        require(name in declarations and declarations[name]["exported"] is True
                and declarations[name]["required_public"] is True
                and declarations[name]["private"] is False, "Public head missing from exhaustive scan: " + name)
        require(row["type"] == declarations[name]["type"], "Type transcripts disagree: " + name)
    for name, row in declarations.items():
        require(row["module"] in IMPLEMENTATIONS and set(row["axioms"]) <= STD3,
                "Unexpected origin or recursive axiom: " + name)
        require(row["type"] and "⋯" not in row["type"], "Incomplete elaborated type: " + name)
    for name, row in contracts.items():
        require(row["module"] == required[name]["origin"] and row["body"] and "⋯" not in row["body"],
                "Incomplete original coefficient definition: " + name)
    for module, row in origins.items():
        subset = [item for item in declarations.values() if item["module"] == module]
        require(row["declarations"] == len(subset) and row["private"] == sum(item["private"] for item in subset),
                "Actual-origin counts disagree: " + module)
    require(len(rows["TOTAL"]) == 1, "Missing or duplicate audit total")
    total = rows["TOTAL"][0]
    require(total["modules"] == 3 and total["declarations"] == len(declarations)
            and total["required_public"] == 34 and total["required_theorems"] == 25
            and total["required_definitions"] == 9, "Exhaustive audit totals disagree")
    return {
        "schema": "continuation-moving-labels-b376-evidence/v1",
        "status": "passed", "action": ACTION,
        "acceptance": "Executable evidence only; independent full-contract and evidence review remain required",
        "source_commit": plan["source_commit"], "run": str(run),
        "compiler_sha256": COMPILER, "source_sha256": plan["source_sha256"],
        "fresh_roots": list(records), "fresh_output_count": len(outputs),
        "audit": total, "audit_log_sha256": sha(audit_log),
        "expected_inventory_sha256": sha(expected_file),
        "plan_sha256": sha(run / "plan.json"),
        "invocation_sha256": sha(run / "invocation.json"),
        "strict_results_sha256": sha(run / "strict-results.json"),
        "strict_inherited_sha256": sha(run / "strict-inherited.json"),
        "qualification_sha256": sha(build / "qualification.json"),
        "harness_sha256": invocation["harness_sha256"],
        "verifier_sha256": sha(Path(__file__)),
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--build", required=True, type=Path)
    parser.add_argument("--run", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    report = verify(args.repo.resolve(), args.build.resolve(), args.run.resolve())
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"status": report["status"], "fresh_roots": len(report["fresh_roots"]),
                      "declarations": report["audit"]["declarations"], "output": str(args.output)}))


if __name__ == "__main__":
    main()
