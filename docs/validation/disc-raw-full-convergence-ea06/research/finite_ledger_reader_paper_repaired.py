#!/usr/bin/env python3
"""Reconcile the finite raw-disc audit ledger against independent pinned criteria.

This reader is one bounded subcheck. The caller must independently authenticate
the complete packet, both fresh audit receipts, all source and output hashes,
and the unchanged common gate before this ledger can support proof acceptance.
It preserves every finite row and makes no mathematical acceptance decision.
"""
from __future__ import annotations

import argparse
import hashlib
import json
from pathlib import Path
import re

PROOF = "c10424e64241b8da8ca90f7a1cf159f84deca391"
CRITERIA_SHA256 = "05d154345460417fed002d68c663a03012f1318af838ca9b9a3024adae976658"
MAX_LOG_BYTES = 64 * 1024**2
MAX_LINE_BYTES = 1024**2
MARKERS = {
    "DISC_RAW_FULL_CONVERGENCE_AXIOMS": "declarations",
    "DISC_RAW_FULL_CONVERGENCE_ORIGIN": "origins",
    "DISC_RAW_FULL_CONVERGENCE_CONTRACT": "contracts",
    "DISC_RAW_FULL_CONVERGENCE_SUMMARY": "summaries",
}
INFO_PREFIX = re.compile(r"(?:[^\r\n]+:\d+:\d+: )?info: ")
DIAGNOSTIC = re.compile(r"(?:^|:\s)(?:error|warning):", re.IGNORECASE)


def require(value, message):
    if not value:
        raise ValueError(message)


def sha_file(path):
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON object key")
        result[key] = value
    return result


def json_value(raw):
    return json.loads(raw, object_pairs_hook=unique_object,
                      parse_constant=lambda value: (_ for _ in ()).throw(
                          ValueError("Nonfinite JSON constant: " + value)))


def nonnegative_integer(value):
    return type(value) is int and value >= 0


def reconcile(log, audit_source, contract_source, criteria_path):
    criteria_raw = criteria_path.read_bytes()
    require(hashlib.sha256(criteria_raw).hexdigest() == CRITERIA_SHA256,
            "Independent finite audit criteria bytes differ")
    criteria = json_value(criteria_raw.decode("utf-8", errors="strict"))
    require(criteria["schema"] == "ea06-disc-raw-finite-audit-review-criteria/v1"
            and criteria["proof_commit"] == PROOF,
            "Independent criteria identity differs")
    bindings = criteria["source_bindings"]
    for key, path in (("audit", audit_source), ("contract_audit", contract_source)):
        require(path.is_file() and not path.is_symlink()
                and sha_file(path) == bindings[key]["sha256"],
                "Pinned audit source differs: " + key)
    require(log.is_file() and not log.is_symlink()
            and 0 < log.stat().st_size <= MAX_LOG_BYTES,
            "Unexpected bounded audit log")
    before = {
        "criteria": hashlib.sha256(criteria_raw).hexdigest(),
        "audit_source": sha_file(audit_source),
        "contract_source": sha_file(contract_source),
        "audit_log": sha_file(log),
    }
    buckets = {value: [] for value in MARKERS.values()}
    complete = False
    observed = hashlib.sha256()
    read_bytes = 0
    with log.open("rb") as stream:
        while raw := stream.readline(MAX_LINE_BYTES + 1):
            require(len(raw) <= MAX_LINE_BYTES, "Unexpected oversized finite audit line")
            read_bytes += len(raw)
            require(read_bytes <= MAX_LOG_BYTES, "Audit log exceeded reviewed bound")
            observed.update(raw)
            line = raw.decode("utf-8", errors="strict").rstrip("\r\n")
            require(not DIAGNOSTIC.search(line), "Lean warning/error is present in audit log")
            selected = [(marker, category, line.find(marker + " "))
                        for marker, category in MARKERS.items() if marker in line]
            if not selected:
                continue
            require(len(selected) == 1, "Ambiguous finite audit marker")
            marker, category, position = selected[0]
            require(position >= 0 and not complete, "Malformed or post-summary audit record")
            prefix = line[:position]
            require(prefix == "" or INFO_PREFIX.fullmatch(prefix) is not None,
                    "Unexpected finite audit message prefix")
            payload = line[position + len(marker) + 1:]
            row = json_value(payload)
            require(isinstance(row, dict), "Finite audit row must be an object")
            buckets[category].append(row)
            if category == "summaries":
                complete = True
    require(read_bytes == log.stat().st_size and observed.hexdigest() == before["audit_log"],
            "Audit log changed while being read")
    require(len(buckets["summaries"]) == 1, "Exactly one complete summary is required")
    declarations = buckets["declarations"]
    origins = buckets["origins"]
    contracts = buckets["contracts"]
    summary = buckets["summaries"][0]
    expected_origins = criteria["expected_origins"]
    owner_names = [item["module"] for item in expected_origins]
    require(len(owner_names) == len(set(owner_names)) == 9,
            "Independent origin inventory differs")
    required = {}
    for item in expected_origins:
        for declaration in item["required_public"]:
            name = declaration["name"]
            require(name not in required, "Duplicate required declaration in criteria")
            required[name] = (item["module"], declaration["kind"])
    require(len(required) == 74, "Independent public inventory differs")
    allowed_axioms = set(criteria["allowed_recursive_axioms"])
    require(allowed_axioms == {"propext", "Classical.choice", "Quot.sound"},
            "Independent recursive axiom policy differs")
    allowed_kinds = set(criteria["allowed_owned_kinds"])
    fields = set(criteria["required_row_fields"])
    all_names, actual_required, by_owner, axiom_union = set(), {}, {}, set()
    by_name = {}
    for row in declarations:
        require(set(row) == fields, "Finite declaration row schema differs")
        name, owner, kind = row["name"], row["module"], row["kind"]
        require(isinstance(name, str) and 0 < len(name) <= 4096
                and name not in all_names and owner in owner_names
                and kind in allowed_kinds and kind != "axiom",
                "Invalid, duplicate, unexpected-origin or unsupported declaration")
        all_names.add(name)
        by_name[name] = row
        for key in ("private", "exported", "required_public", "has_value",
                    "has_definition_body", "unsafe", "partial"):
            require(type(row[key]) is bool, "Finite declaration flag is not boolean")
        require(row["unsafe"] is False and row["partial"] is False,
                "Owned unsafe or partial declaration")
        require(isinstance(row["level_parameters"], list)
                and all(isinstance(x, str) for x in row["level_parameters"])
                and len(row["level_parameters"]) == len(set(row["level_parameters"])),
                "Malformed universe-parameter inventory")
        require(isinstance(row["axioms"], list)
                and all(isinstance(x, str) for x in row["axioms"])
                and len(row["axioms"]) == len(set(row["axioms"]))
                and set(row["axioms"]) <= allowed_axioms,
                "Unexpected or repeated recursive axiom")
        axiom_union.update(row["axioms"])
        require(row["has_definition_body"] == (kind in {"definition", "opaque"}),
                "Definition-body flag differs from declaration kind")
        require(not row["has_definition_body"] or row["has_value"],
                "Definition body lacks an actual value")
        if kind == "theorem":
            require(row["has_value"], "Theorem lacks an actual proof value")
        if row["required_public"]:
            require(not row["private"] and row["exported"],
                    "Required public declaration is private or unexported")
            actual_required[name] = (owner, kind)
        by_owner.setdefault(owner, []).append(row)
    require(actual_required == required, "Exact required name/owner/kind inventory differs")
    require(len(origins) == 9 and [row.get("module") for row in origins] == owner_names,
            "Exact origin summary inventory/order differs")
    origin_fields = {"module", "declarations", "private", "public",
                     "required_public", "definition_bodies"}
    for row in origins:
        require(set(row) == origin_fields, "Origin summary schema differs")
        rows = by_owner.get(row["module"], [])
        require(bool(rows), "Empty actual-origin inventory")
        expected = {
            "module": row["module"], "declarations": len(rows),
            "private": sum(r["private"] for r in rows),
            "public": sum(r["exported"] for r in rows),
            "required_public": sum(r["required_public"] for r in rows),
            "definition_bodies": sum(r["has_definition_body"] for r in rows),
        }
        require(all(nonnegative_integer(row[k]) for k in origin_fields - {"module"})
                and row == expected, "Origin counts do not reconcile all actual rows")
    require(len(contracts) == 4 and contracts == criteria["expected_contract_rows"],
            "Exact four original-contract certificate rows differ")
    for row in contracts:
        require(type(row["checked"]) is bool and row["checked"] is True,
                "Contract certificate was not checked")
        declaration = by_name[row["declaration"]]
        certificate = by_name[row["contract_declaration"]]
        require(declaration["required_public"] and certificate["required_public"]
                and certificate["kind"] == "theorem" and certificate["has_value"]
                and certificate["exported"] and not certificate["private"]
                and certificate["module"] ==
                    "JainFirst.Unconditional.DiscRawFullConvergence.ContractAudit",
                "Contract row is not tied to its independently audited theorem")
    expected_summary = {
        "origins": 9, "contracts": 4, "declarations": len(declarations),
        "private": sum(r["private"] for r in declarations),
        "public": sum(r["exported"] for r in declarations),
        "has_value": sum(r["has_value"] for r in declarations),
        "required_public": len(required),
        "definition_bodies": sum(r["has_definition_body"] for r in declarations),
        "no_owned_axioms": True, "no_unsafe": True, "no_partial": True, "no_sorry": True,
    }
    require(set(summary) == set(expected_summary) | {"distinct_axioms"},
            "Whole-summary schema differs")
    require(isinstance(summary["distinct_axioms"], list)
            and all(isinstance(x, str) for x in summary["distinct_axioms"])
            and len(summary["distinct_axioms"]) == len(set(summary["distinct_axioms"]))
            and set(summary["distinct_axioms"]) == axiom_union,
            "Whole-summary recursive axiom union differs")
    for key, value in expected_summary.items():
        require(type(summary[key]) is type(value) and summary[key] == value,
                "Whole-summary value differs: " + key)
    after = {
        "criteria": sha_file(criteria_path),
        "audit_source": sha_file(audit_source),
        "contract_source": sha_file(contract_source),
        "audit_log": sha_file(log),
    }
    require(before == after, "Finite ledger inputs changed during reconciliation")
    return {
        "schema": "ea06-disc-raw-finite-ledger-reconciliation/v1",
        "proof_commit": PROOF,
        "result": "finite-ledger-consistent",
        "inputs_sha256": before,
        "input_boundary_stable": True,
        "audit_log_bytes": read_bytes,
        "declarations": declarations, "origins": origins, "contracts": contracts,
        "summary": summary,
        "acceptance": "none; authenticated complete packet, fresh common gate and independent original-contract review remain separate",
    }


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--audit-log", required=True, type=Path)
    parser.add_argument("--audit-source", required=True, type=Path)
    parser.add_argument("--contract-source", required=True, type=Path)
    parser.add_argument("--criteria", required=True, type=Path)
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    require(not args.output.exists(), "Use a new immutable ledger report path")
    self_before = sha_file(Path(__file__))
    report = reconcile(args.audit_log, args.audit_source, args.contract_source, args.criteria)
    report["reader_sha256"] = self_before
    require(sha_file(Path(__file__)) == self_before, "Reader source changed")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    with args.output.open("x") as stream:
        json.dump(report, stream, indent=2, sort_keys=True)
        stream.write("\n")
    print(json.dumps({"result": report["result"], "origins": 9, "required_public": 74,
                      "contracts": 4, "declarations": report["summary"]["declarations"],
                      "report_sha256": sha_file(args.output), "acceptance": "none"}))


if __name__ == "__main__":
    main()
