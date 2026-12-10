#!/usr/bin/env python3
"""Fail-closed structural check of ContinuationLimitUniqueness.Audit output.

This verifies a complete, internally consistent audit transcript, including
private/generated originating declarations. It does not authenticate a compiler
run, establish cache provenance, or replace independent mathematical review.
Those checks must use the exact source pin and the original build evidence.

Usage: python3 tools/lean/continuation_limit_uniqueness_audit_268b.py LOG \
    --repo . --output /path/to/scan.json
"""

from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import json
from pathlib import Path
import re
import sys
from typing import Any


PREFIX = "JainFirst.Unconditional.ContinuationLimitUniqueness."
MARKER = "CONTINUATION_LIMIT_UNIQUENESS"
ALLOWED_AXIOMS = frozenset(("propext", "Classical.choice", "Quot.sound"))
KINDS = frozenset(("definition", "theorem", "opaque", "quotient",
                   "inductive", "constructor", "recursor"))
GROUPS = {
    "Convergence": [
        ("CompactReading", "definition"),
        ("FirstJetReading", "inductive"),
        ("FirstJetReading.mk", "constructor"),
        ("SmoothReading", "inductive"),
        ("SmoothReading.mk", "constructor"),
        ("CompactReading.tendsto_at", "theorem"),
        ("SmoothReading.firstJetReading", "theorem"),
    ],
    "Central": [(name, "theorem") for name in (
        "central_map_unique", "central_full_ends_eq", "continuation_eq_of_map_eq",
        "not_interior_and_negative_reading", "not_interior_and_positive_reading")],
    "EndAccounting": [("DensityReading", "definition")] + [
        (name, "theorem") for name in (
            "densityReading_of_openStrip", "integral_closedStrip_eq_openStrip",
            "central_and_escaping_energy_le_limit", "exists_frequently_bounded_end_centres",
            "exists_frequently_bounded_native_end_centres",
            "not_frequently_bounded_of_opposite_centres")],
    "EndComparison": [(name, "theorem") for name in (
        "map_eq_shift_of_bounded_centres", "map_eq_shift_of_frequently_bounded_centres",
        "full_chords_eq_of_map_eq_shift", "stripPoint_eq_of_frequently_bounded_centres")],
    "Density": [(name, "theorem") for name in (
        "central_densityReading", "end_densityReading", "negative_end_densityReading",
        "positive_end_densityReading")],
    "Native": [(name, "definition") for name in (
        "NegativeBoundary", "PositiveBoundary", "NativeLimit", "NegativeConverges",
        "PositiveConverges", "NativeConverges")] + [(name, "theorem") for name in (
        "negative_limit_unique", "positive_limit_unique", "not_negative_and_positive_limits",
        "native_limit_unique", "native_indexOne_limit_unique")],
    "Paper": [(name, "definition") for name in (
        "negativeBoundaryOfRepresentatives", "positiveBoundaryOfRepresentatives")] + [
        (name, "theorem") for name in (
            "negativeBoundary_has_representative", "positiveBoundary_has_representative",
            "admissibleFamily_native_limit_unique", "admissibleFamily_indexOne_limit_unique")],
}
OWNERS = tuple(PREFIX + module for module in GROUPS)
REQUIRED = {PREFIX + name: (PREFIX + owner, kind)
            for owner, rows in GROUPS.items() for name, kind in rows}
CONTRACTS = frozenset(name for name, (_, kind) in REQUIRED.items() if kind == "definition")
ROW_KINDS = ("PUBLIC", "CONTRACT", "AXIOMS", "ORIGIN", "TOTAL")
assert len(OWNERS) == 7 and len(REQUIRED) == 44 and len(CONTRACTS) == 10


class AuditError(ValueError):
    """The supplied output is missing, malformed, or fails an audit invariant."""


def require(condition: bool, message: str) -> None:
    if not condition:
        raise AuditError(message)


def unique_object(pairs: list[tuple[str, Any]]) -> dict[str, Any]:
    result: dict[str, Any] = {}
    for key, value in pairs:
        require(key not in result, f"Duplicate JSON key: {key}")
        result[key] = value
    return result


def reject_constant(value: str) -> None:
    raise AuditError(f"Non-finite JSON constant: {value}")


def read_rows(text: str) -> dict[str, list[dict[str, Any]]]:
    rows: dict[str, list[dict[str, Any]]] = {kind: [] for kind in ROW_KINDS}
    pattern = re.compile(r"\b" + MARKER + r"_(PUBLIC|CONTRACT|AXIOMS|ORIGIN|TOTAL)\s+(\{.*\})\s*$")
    for line_number, line in enumerate(text.splitlines(), 1):
        require(not re.search(r"(^error:|:\d+:\d+: error:)", line),
                f"Lean error diagnostic in transcript at line {line_number}")
        require("declaration uses 'sorry'" not in line,
                f"A sorry diagnostic appears at line {line_number}")
        if MARKER not in line:
            continue
        match = pattern.search(line)
        require(match is not None, f"Malformed audit marker at line {line_number}")
        assert match is not None
        try:
            row = json.loads(match.group(2), object_pairs_hook=unique_object,
                             parse_constant=reject_constant)
        except (json.JSONDecodeError, AuditError) as error:
            raise AuditError(f"Invalid audit JSON at line {line_number}: {error}") from error
        require(isinstance(row, dict), f"Non-object audit row at line {line_number}")
        rows[match.group(1)].append(row)
    require(len(rows["TOTAL"]) == 1, "Expected exactly one completed TOTAL row")
    return rows


def index_rows(rows: list[dict[str, Any]], field: str, label: str) -> dict[str, dict[str, Any]]:
    result: dict[str, dict[str, Any]] = {}
    for row in rows:
        value = row.get(field)
        require(isinstance(value, str) and bool(value), f"{label}: missing {field}")
        require(value not in result, f"{label}: duplicate {value}")
        result[value] = row
    return result


def natural(row: dict[str, Any], key: str, label: str) -> int:
    value = row.get(key)
    require(type(value) is int and value >= 0, f"{label}: invalid natural {key}")
    return value


def boolean(row: dict[str, Any], key: str, label: str) -> bool:
    value = row.get(key)
    require(type(value) is bool, f"{label}: invalid boolean {key}")
    return value


def strings(row: dict[str, Any], key: str, label: str) -> set[str]:
    value = row.get(key)
    require(isinstance(value, list) and all(isinstance(s, str) and s for s in value),
            f"{label}: invalid string list {key}")
    require(len(set(value)) == len(value), f"{label}: duplicate entries in {key}")
    return set(value)


def complete_text(row: dict[str, Any], key: str, label: str) -> None:
    value = row.get(key)
    require(isinstance(value, str) and bool(value.strip()), f"{label}: missing {key}")
    require("⋯" not in value and "…" not in value, f"{label}: truncated {key}")


def counts(declarations: list[dict[str, Any]], required: dict[str, tuple[str, str]]) -> dict[str, int]:
    kinds = Counter(kind for _, kind in required.values())
    return {
        "declarations": len(declarations),
        "private": sum(row["private"] for row in declarations),
        "exported": sum(row["exported"] for row in declarations),
        "required_public": len(required),
        "required_theorems": kinds["theorem"],
        "required_definitions": kinds["definition"],
        "required_inductives": kinds["inductive"],
        "required_constructors": kinds["constructor"],
        "contract_definitions": sum(name in CONTRACTS for name in required),
    }


def check_counts(summary: dict[str, Any], expected: dict[str, int], label: str) -> None:
    for key, value in expected.items():
        require(natural(summary, key, label) == value, f"{label}: wrong {key}; expected {value}")


def validate_rows(rows: dict[str, list[dict[str, Any]]]) -> dict[str, Any]:
    public = index_rows(rows["PUBLIC"], "name", "PUBLIC")
    contracts = index_rows(rows["CONTRACT"], "name", "CONTRACT")
    declarations = index_rows(rows["AXIOMS"], "name", "AXIOMS")
    origins = index_rows(rows["ORIGIN"], "module", "ORIGIN")
    require(set(public) == set(REQUIRED), "Required PUBLIC inventory differs from the 44 reviewed heads")
    require(set(contracts) == CONTRACTS, "CONTRACT inventory differs from the ten reviewed definitions")
    require(set(origins) == set(OWNERS), "ORIGIN inventory differs from the seven reviewed implementations")
    require(set(REQUIRED) <= set(declarations), "A required head lacks its actual-origin AXIOMS row")
    for name, row in declarations.items():
        require(row.get("module") in OWNERS, f"{name}: unknown actual origin")
        require(row.get("kind") in KINDS, f"{name}: originating axiom or unknown declaration kind")
        require(not boolean(row, "unsafe", name), f"{name}: unsafe originating declaration")
        require(not boolean(row, "partial", name), f"{name}: partial originating declaration")
        boolean(row, "private", name)
        boolean(row, "exported", name)
        require(boolean(row, "required_public", name) == (name in REQUIRED),
                f"{name}: incorrect required-public flag")
        natural(row, "type_fingerprint", name)
        require(strings(row, "axioms", name) <= ALLOWED_AXIOMS, f"{name}: nonstandard recursive axiom")
    for name, (owner, kind) in REQUIRED.items():
        row, actual = public[name], declarations[name]
        require(row.get("module") == owner == actual.get("module"), f"{name}: wrong declaration owner")
        require(row.get("kind") == kind == actual.get("kind"), f"{name}: wrong declaration kind")
        require(actual["exported"] and not actual["private"], f"{name}: required head not public")
        require(natural(row, "type_fingerprint", name) == actual["type_fingerprint"],
                f"{name}: PUBLIC/AXIOMS type fingerprint mismatch")
        strings(row, "level_parameters", name)
        complete_text(row, "type", name)
    for name, row in contracts.items():
        require(row.get("module") == REQUIRED[name][0], f"{name}: wrong contract owner")
        natural(row, "body_fingerprint", name)
        complete_text(row, "body", name)
    all_axioms: set[str] = set()
    for owner in OWNERS:
        originated = [row for row in declarations.values() if row["module"] == owner]
        require(bool(originated), f"{owner}: empty actual-origin enumeration")
        required = {name: pair for name, pair in REQUIRED.items() if pair[0] == owner}
        check_counts(origins[owner], counts(originated, required), owner)
        axioms = set().union(*(set(row["axioms"]) for row in originated))
        require(strings(origins[owner], "distinct_axioms", owner) == axioms,
                f"{owner}: distinct-axiom summary mismatch")
        all_axioms.update(axioms)
    total = rows["TOTAL"][0]
    check_counts(total, {"modules": len(OWNERS), **counts(list(declarations.values()), REQUIRED)}, "TOTAL")
    require(strings(total, "allowed_axioms", "TOTAL") == ALLOWED_AXIOMS, "TOTAL: wrong axiom allowlist")
    require(strings(total, "distinct_axioms", "TOTAL") == all_axioms, "TOTAL: wrong observed axioms")
    return {
        "transcript_complete": True,
        "modules": len(OWNERS), "required_public": len(REQUIRED),
        "contract_definitions": len(CONTRACTS),
        "actual_origin_declarations": len(declarations),
        "private_declarations": total["private"],
        "observed_axioms": sorted(all_axioms),
        "origins": [origins[owner] for owner in OWNERS],
    }


def strip_comments_and_strings(source: str) -> str:
    """Keep newlines while discarding nested Lean comments and string contents."""
    out: list[str] = []
    index = depth = 0
    in_string = False
    while index < len(source):
        if depth:
            if source.startswith("/-", index):
                depth += 1
                out.extend("  ")
                index += 2
            elif source.startswith("-/", index):
                depth -= 1
                out.extend("  ")
                index += 2
            else:
                out.append("\n" if source[index] == "\n" else " ")
                index += 1
        elif in_string:
            if source[index] == "\\" and index + 1 < len(source):
                out.extend("  ")
                index += 2
            else:
                in_string = source[index] != '"'
                out.append("\n" if source[index] == "\n" else " ")
                index += 1
        elif source.startswith("/-", index):
            depth = 1
            out.extend("  ")
            index += 2
        elif source.startswith("--", index):
            end = source.find("\n", index)
            end = len(source) if end < 0 else end
            out.extend(" " * (end - index))
            index = end
        elif source[index] == '"':
            in_string = True
            out.append(" ")
            index += 1
        else:
            out.append(source[index])
            index += 1
    require(depth == 0 and not in_string, "Unclosed comment or string in implementation source")
    return "".join(out)


def source_inventory(repo: Path) -> list[dict[str, Any]]:
    report: list[dict[str, Any]] = []
    declaration = re.compile(
        r"^\s*((?:(?:private|public|protected|noncomputable|nonrec)\s+)*)"
        r"(def|theorem|structure)\s+([A-Za-z0-9_'.]+)", re.MULTILINE)
    kind_map = {"def": "definition", "theorem": "theorem", "structure": "inductive"}
    for owner in OWNERS:
        path = repo / (owner.replace(".", "/") + ".lean")
        data = path.read_bytes()
        source = strip_comments_and_strings(data.decode("utf-8"))
        require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|partial)\b", source),
                f"{owner}: prohibited implementation token")
        exported = [(PREFIX + name, kind_map[kind])
                    for modifiers, kind, name in declaration.findall(source)
                    if "private" not in modifiers.split()]
        require(len(exported) == len(set(exported)), f"{owner}: duplicate source head")
        expected = {(name, kind) for name, (module, kind) in REQUIRED.items()
                    if module == owner and kind != "constructor"}
        require(set(exported) == expected, f"{owner}: source-declared public inventory changed")
        report.append({"module": owner, "path": str(path.resolve()),
                       "sha256": hashlib.sha256(data).hexdigest(),
                       "source_declared_public": len(exported)})
    audit = repo / "JainFirst/Unconditional/ContinuationLimitUniqueness/Audit.lean"
    data = audit.read_bytes()
    report.append({"module": PREFIX + "Audit", "path": str(audit.resolve()),
                   "sha256": hashlib.sha256(data).hexdigest()})
    return report


def main() -> int:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("audit_log", type=Path)
    parser.add_argument("--repo", type=Path, help="Also verify the reviewed source-head inventory and record hashes")
    parser.add_argument("--output", type=Path, help="Write the same JSON report emitted on stdout")
    args = parser.parse_args()
    report: dict[str, Any] = {
        "schema": "continuation-limit-uniqueness-audit-scan-v1",
        "status": "rejected",
        "limitation": "Transcript consistency only; authentic compilation, exact-source cache provenance and independent mathematical acceptance are separate gates.",
    }
    try:
        log_data = args.audit_log.read_bytes()
        report["audit_log"] = str(args.audit_log.resolve())
        report["audit_log_sha256"] = hashlib.sha256(log_data).hexdigest()
        report.update(validate_rows(read_rows(log_data.decode("utf-8"))))
        if args.repo is not None:
            report["source_inventory"] = source_inventory(args.repo)
        report["status"] = "transcript-validated"
    except (OSError, UnicodeError, AuditError) as error:
        report["error"] = str(error)
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.output is not None:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered)
    sys.stdout.write(rendered)
    return 0 if report["status"] == "transcript-validated" else 1


if __name__ == "__main__":
    raise SystemExit(main())
