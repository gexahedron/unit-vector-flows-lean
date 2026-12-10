#!/usr/bin/env python3
"""Reconcile a complete constructed-moving audit log with its exact review inventory.

This checks records emitted by Lean. It does not replace fresh strict compilation
or authenticate the compiler/import receipts; that separate evidence is required.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path


MARKERS = {
    "public": "MOVING_CONSTRUCTED_PUBLIC",
    "bodies": "MOVING_CONSTRUCTED_BODY",
    "axioms": "MOVING_CONSTRUCTED_AXIOMS",
    "origins": "MOVING_CONSTRUCTED_ORIGIN",
    "total": "MOVING_CONSTRUCTED_TOTAL",
}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def require(condition: bool, message: str) -> None:
    if not condition:
        raise ValueError(message)


def digest(path: Path) -> str:
    return hashlib.sha256(path.read_bytes()).hexdigest()


def keyed(rows: list[dict], field: str, label: str) -> dict[str, dict]:
    out: dict[str, dict] = {}
    for row in rows:
        key = row[field]
        require(key not in out, f"Duplicate {label}: {key}")
        out[key] = row
    return out


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--log", required=True, type=Path)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--inventory", type=Path, default=Path(__file__).with_name("audit-inventory.json"))
    parser.add_argument("--source-review", type=Path,
                        default=Path(__file__).with_name("source-review-snapshot") / "manifest.json")
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()

    inventory = json.loads(args.inventory.read_text())
    review = json.loads(args.source_review.read_text())
    records: dict[str, list[dict]] = {k: [] for k in MARKERS}
    for line in args.log.read_text().splitlines():
        for kind, marker in MARKERS.items():
            token = marker + " "
            offset = line.find(token)
            if offset >= 0:
                payload, end = json.JSONDecoder().raw_decode(line[offset + len(token):])
                require(not line[offset + len(token) + end:].strip(), f"Trailing audit record bytes: {marker}")
                records[kind].append(payload)

    public = keyed(records["public"], "name", "public head")
    bodies = keyed(records["bodies"], "name", "expanded body")
    axioms = keyed(records["axioms"], "name", "actual-origin declaration")
    origins = keyed(records["origins"], "module", "origin summary")
    expected = keyed(inventory["required"], "name", "inventory public head")
    expected_origins = inventory["origins"]
    require(len(set(expected_origins)) == len(expected_origins), "Duplicate inventory origin")
    require(set(origins) == set(expected_origins), "Origin summaries differ from exact inventory")
    require(set(public) == set(expected), "Public heads differ from exact inventory")
    require(set(bodies) == set(inventory["expanded_bodies"]), "Expanded bodies differ from exact inventory")
    require(len(records["total"]) == 1, "Expected exactly one completed total summary")
    total = records["total"][0]

    observed_axioms: set[str] = set()
    for name, row in axioms.items():
        require(row["module"] in origins, f"Unknown actual origin for {name}")
        require(set(row["axioms"]) <= ALLOWED, f"Non-Std3 recursive axiom for {name}")
        require(row["required_public"] == (name in expected), f"Wrong required-head marker: {name}")
        observed_axioms.update(row["axioms"])
    for name, want in expected.items():
        row = public[name]
        require(name in axioms, f"Public head missing actual-origin axiom check: {name}")
        require((row["module"], row["kind"]) == (want["module"], want["kind"]),
                f"Wrong public origin/kind: {name}")
        require(axioms[name]["module"] == want["module"], f"Wrong enumerated origin: {name}")
        require(axioms[name]["kind"] == want["kind"], f"Wrong enumerated kind: {name}")
        require(axioms[name]["exported"] and not axioms[name]["private"], f"Public head not exported: {name}")
        require(row["type"] and "⋯" not in row["type"], f"Empty or abbreviated public type: {name}")
        require(row["type_fingerprint"] == axioms[name]["type_fingerprint"],
                f"Type fingerprint mismatch: {name}")
    for name, row in bodies.items():
        want = expected[name]
        require((row["module"], row["kind"]) == (want["module"], want["kind"]),
                f"Wrong body origin/kind: {name}")
        require(row["body"] and "⋯" not in row["body"], f"Empty or abbreviated body: {name}")
        require(want["kind"] == "definition" or name in inventory["explicit_instance_proof_bodies"],
                f"Unapproved theorem proof body: {name}")

    def compare_counts(summary: dict, declarations: list[dict], required: list[dict]) -> None:
        checks = {
            "declarations": len(declarations),
            "private": sum(row["private"] for row in declarations),
            "exported": sum(row["exported"] for row in declarations),
            "required_public": len(required),
            "required_theorems": sum(row["kind"] == "theorem" for row in required),
            "required_definitions": sum(row["kind"] == "definition" for row in required),
            "required_inductives": sum(row["kind"] == "inductive" for row in required),
            "required_constructors": sum(row["kind"] == "constructor" for row in required),
        }
        for field, value in checks.items():
            require(summary[field] == value, f"Incorrect {field} in {summary.get('module', 'TOTAL')}")
        all_axioms = set().union(*(set(row["axioms"]) for row in declarations))
        require(set(summary["distinct_axioms"]) == all_axioms, "Axiom union differs from enumerated declarations")

    for module, summary in origins.items():
        declarations = [row for row in axioms.values() if row["module"] == module]
        required = [row for row in expected.values() if row["module"] == module]
        require(bool(declarations) and bool(required), f"Empty origin: {module}")
        compare_counts(summary, declarations, required)
    compare_counts(total, list(axioms.values()), list(expected.values()))
    require(total["modules"] == len(origins), "Total origin count differs")
    require(total["expanded_bodies"] == len(bodies), "Total expanded body count differs")
    require(set(total["allowed_axioms"]) == ALLOWED, "Audit allowed-axiom set changed")

    source_rows = keyed(review["entries"], "path", "reviewed source")
    for module in expected_origins:
        path = module.replace(".", "/") + ".lean"
        require(path in source_rows, f"Origin lacks independent source review: {module}")
        row = source_rows[path]
        require(digest(args.repo / path) == row["sha256"], f"Current source differs from review: {path}")
        snapshot = args.source_review.parent.parent / row["snapshot"]
        require(digest(snapshot) == row["sha256"], f"Review snapshot hash differs: {path}")

    result = {
        "status": "audit-log-reconciled; strict compiler/import provenance requires separate review",
        "audit_log_sha256": digest(args.log),
        "inventory_sha256": digest(args.inventory),
        "source_review_manifest_sha256": digest(args.source_review),
        "origins": len(origins),
        "required_public_heads": len(public),
        "expanded_bodies": len(bodies),
        "actual_origin_declarations": len(axioms),
        "private_declarations": sum(row["private"] for row in axioms.values()),
        "recursive_axioms": sorted(observed_axioms),
        "source_sha256": {path: row["sha256"] for path, row in source_rows.items()},
    }
    rendered = json.dumps(result, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.write_text(rendered)
    print(rendered, end="")


if __name__ == "__main__":
    main()
