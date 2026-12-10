#!/usr/bin/env python3
"""Check every row of one complete composition-preglue Audit execution.

This is a read-only structural evidence checker. Exit 0 means only that the
supplied log is internally complete and consistent with the pinned inventory.
It never establishes source/run authenticity, compiler success, mathematical
contract fidelity, or final proof acceptance. Those gates remain explicit.
"""
from __future__ import annotations

import argparse
from collections import Counter
import gzip
import hashlib
import json
from pathlib import Path
import re
import sys

EXPECTATIONS_SHA256 = "62925e9af261634bba8f31542253fd638ebf69097dabf9429cda55bee04e029a"
EXPECTATIONS_SCHEMA = "composition-preglue-executed-audit-expectations-v2"
PREFIX = "HOMOTOPY_COMPOSITION_PREGLUE_"
TIMESTAMP = re.compile(r"^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z ")
KINDS = {"definition", "theorem", "opaque", "quotient", "inductive", "constructor", "recursor"}
FIELDS = {
    "PUBLIC": {"name", "module", "kind", "level_parameters", "type_fingerprint", "type", "raw_type"},
    "CONTRACT": {"name", "module", "body_fingerprint", "body", "raw_body"},
    "AXIOMS": {"name", "module", "kind", "private", "exported", "required_public",
               "unsafe", "partial", "type_fingerprint", "type", "raw_type", "axioms"},
    "ORIGIN": {"module", "declarations", "private", "exported", "required_public",
               "required_theorems", "required_definitions", "required_inductives",
               "required_constructors", "contract_definitions", "distinct_axioms"},
    "TOTAL": {"modules", "declarations", "private", "exported", "required_public",
              "required_theorems", "required_definitions", "required_inductives",
              "required_constructors", "contract_definitions", "allowed_axioms",
              "distinct_axioms"},
}


class CheckFailure(ValueError):
    pass


def require(condition, message):
    if not condition:
        raise CheckFailure(message)


def strict_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON object key")
        result[key] = value
    return result


def invalid_constant(_):
    raise CheckFailure("Non-standard JSON numeric constant")


def parse_json(text):
    return json.loads(text, object_pairs_hook=strict_object, parse_constant=invalid_constant)


def digest_file(path, maximum):
    require(path.is_file() and path.stat().st_size <= maximum, "Input file missing or oversized")
    with path.open("rb") as stream:
        return hashlib.file_digest(stream, "sha256").hexdigest()


def string(value, label, maximum=None):
    require(isinstance(value, str) and value != "", label + " must be a nonempty string")
    require(maximum is None or len(value) <= maximum, label + " is oversized")
    return value


def natural(value, label):
    require(type(value) is int and value >= 0, label + " must be a natural number")
    return value


def fingerprint(value, label):
    natural(value, label)
    require(value < 2**64, label + " is not a UInt64 fingerprint")
    return value


def strings(value, label):
    require(isinstance(value, list), label + " must be an array")
    for item in value:
        string(item, label + " item", 4096)
    require(len(value) == len(set(value)), label + " contains duplicates")
    return value


def text_digest(value, label, pretty=False):
    string(value, label)
    if pretty:
        require("⋯" not in value, label + " contains an omitted-expression marker")
        require(not value.startswith(("failed to pretty print expression",
                                      "[Error pretty printing expression:")),
                label + " contains a pretty-printer fallback diagnostic")
    return hashlib.sha256(value.encode("utf-8")).hexdigest()


def validate_expectations(value):
    require(value["schema"] == EXPECTATIONS_SCHEMA, "Wrong expectations schema")
    require(value["audit"]["blob"] == "10a15b9186c9e6a6badefbe9bbbbc7772e7f5d3d",
            "Wrong reviewed Audit source")
    owners = strings(value["owners"], "expected owners")
    require(len(owners) == 7, "Expected exactly seven owners")
    required = value["required"]
    require(isinstance(required, list) and len(required) == 54, "Expected54 explicit heads")
    heads = {}
    for row in required:
        require(set(row) == {"name", "owner", "kind"}, "Wrong expected-head fields")
        name = string(row["name"], "expected head", 4096)
        require(name not in heads and row["owner"] in owners, "Duplicate head or unknown owner")
        require(row["kind"] in {"definition", "theorem", "inductive", "constructor"},
                "Unexpected explicit-head kind")
        heads[name] = row
    require(Counter(row["kind"] for row in required) ==
            Counter({"theorem": 26, "definition": 16, "inductive": 6, "constructor": 6}),
            "Explicit-head kind counts differ")
    definitions = strings(value["contract_definitions"], "expected definitions")
    require(set(definitions) == {n for n, r in heads.items() if r["kind"] == "definition"},
            "Explicit definition inventory is incomplete")
    require(value["allowed_axioms"] == ["propext", "Classical.choice", "Quot.sound"],
            "Expected axiom allowlist changed")
    manifest = value["contribution_manifest"]["content"]
    require(manifest["action"] == "continuation-homotopies--composition-preglue" and
            manifest["roots"] == owners and
            manifest["audits"] == ["JainFirst.Unconditional.HomotopyCompositionPreglue.Audit"],
            "Owned implementation/Audit manifest differs")
    source_owners = {r["path"][:-5].replace("/", ".") for r in value["implementation_sources"]}
    require(source_owners == set(owners), "Implementation source bindings do not cover owners")
    return heads


def load_expectations(path):
    data = path.read_bytes()
    require(len(data) <= 2 * 1024**2, "Expectations file oversized")
    require(hashlib.sha256(data).hexdigest() == EXPECTATIONS_SHA256,
            "Expectations bytes differ from the independently pinned file")
    value = parse_json(data.decode("utf-8"))
    validate_expectations(value)
    return value


class AuditRows:
    def __init__(self, expected):
        self.expected = expected
        self.required = validate_expectations(expected)
        self.owners = set(expected["owners"])
        self.explicit_definitions = set(expected["contract_definitions"])
        self.allowed_axioms = set(expected["allowed_axioms"])
        self.public, self.contracts, self.actual, self.origins = {}, {}, {}, {}
        self.total = None
        self.record_counts = Counter()
        self.non_audit_lines = 0

    def add_line(self, text, line_number, terminated=True):
        text = TIMESTAMP.sub("", text)
        if not text.startswith(PREFIX):
            require(PREFIX not in text, "Audit tag has an unsupported prefix at line" + str(line_number))
            require(not re.search(r"(^|\s)(?:error|warning):|##\[(?:error|warning)\]", text),
                    "Compiler/provider diagnostic in the purported Audit log")
            self.non_audit_lines += 1
            return
        require(terminated, "Final Audit row lacks its emitted newline")
        require(self.total is None, "Audit record occurs after TOTAL; mixed or repeated executions")
        remainder = text[len(PREFIX):]
        tag, separator, payload = remainder.partition(" ")
        require(separator and tag in FIELDS, "Unknown or malformed Audit row")
        row = parse_json(payload)
        require(isinstance(row, dict), "Audit payload must be a JSON object")
        expected_fields = FIELDS[tag]
        if tag == "CONTRACT" and "explicit_contract" in row:
            expected_fields = expected_fields | {"explicit_contract"}
            require(row["explicit_contract"] is False, "Generated-body marker must be false")
        require(set(row) == expected_fields, "Unexpected or missing fields in " + tag)
        record_sha = hashlib.sha256((PREFIX + tag + " " + payload).encode("utf-8")).hexdigest()
        self.record_counts[tag] += 1

        if tag in {"PUBLIC", "CONTRACT", "AXIOMS"}:
            name = string(row["name"], "declaration name", 4096)
            owner = string(row["module"], "declaration owner", 4096)
            require(owner in self.owners, "Declaration has an unowned origin")
            metadata = {"name": name, "module": owner, "record_sha256": record_sha}
            if tag in {"PUBLIC", "AXIOMS"}:
                kind = string(row["kind"], "declaration kind", 64)
                require(kind in KINDS, "New axiom or unknown originating declaration kind")
                metadata.update(kind=kind,
                    type_fingerprint=fingerprint(row["type_fingerprint"], "type fingerprint"),
                    type_sha256=text_digest(row["type"], "readable type", pretty=True),
                    raw_type_sha256=text_digest(row["raw_type"], "raw type"))
            if tag == "PUBLIC":
                require(name in self.required and name not in self.public,
                        "Unexpected or duplicate required public declaration")
                wanted = self.required[name]
                require(owner == wanted["owner"] and row["kind"] == wanted["kind"],
                        "Public declaration owner/kind differs")
                metadata["level_parameters"] = strings(row["level_parameters"], "universe parameters")
                self.public[name] = metadata
            elif tag == "CONTRACT":
                require(name not in self.contracts, "Duplicate definition-body row")
                explicit = "explicit_contract" not in row
                require(explicit == (name in self.explicit_definitions),
                        "Explicit/generated definition inventory differs")
                metadata.update(explicit_contract=explicit,
                    body_fingerprint=fingerprint(row["body_fingerprint"], "body fingerprint"),
                    body_sha256=text_digest(row["body"], "readable body", pretty=True),
                    raw_body_sha256=text_digest(row["raw_body"], "raw body"))
                self.contracts[name] = metadata
            else:
                require(name not in self.actual, "Duplicate actual-origin declaration")
                for flag in ("private", "exported", "required_public", "unsafe", "partial"):
                    require(type(row[flag]) is bool, "Non-Boolean declaration flag")
                    metadata[flag] = row[flag]
                require(not row["unsafe"] and not row["partial"], "Unsafe or partial declaration")
                require(row["required_public"] == (name in self.required),
                        "Actual required-public marker differs")
                axioms = strings(row["axioms"], "recursive axioms")
                require(set(axioms) <= self.allowed_axioms, "Unexpected recursive axiom")
                metadata["axioms"] = axioms
                self.actual[name] = metadata
        elif tag == "ORIGIN":
            owner = string(row["module"], "origin module", 4096)
            require(owner in self.owners and owner not in self.origins,
                    "Unexpected or duplicate origin summary")
            for key in FIELDS[tag] - {"module", "distinct_axioms"}:
                natural(row[key], key)
            strings(row["distinct_axioms"], "origin distinct axioms")
            self.origins[owner] = row
        else:
            for key in FIELDS[tag] - {"allowed_axioms", "distinct_axioms"}:
                natural(row[key], key)
            strings(row["allowed_axioms"], "total allowed axioms")
            strings(row["distinct_axioms"], "total distinct axioms")
            self.total = row

    def computed_counts(self, owner=None):
        actual = [r for r in self.actual.values() if owner is None or r["module"] == owner]
        required = [r for r in self.required.values() if owner is None or r["owner"] == owner]
        result = {
            "declarations": len(actual),
            "private": sum(r["private"] for r in actual),
            "exported": sum(r["exported"] for r in actual),
            "required_public": len(required),
            "required_theorems": sum(r["kind"] == "theorem" for r in required),
            "required_definitions": sum(r["kind"] == "definition" for r in required),
            "required_inductives": sum(r["kind"] == "inductive" for r in required),
            "required_constructors": sum(r["kind"] == "constructor" for r in required),
            "contract_definitions": sum(r["kind"] == "definition" for r in required),
            "distinct_axioms": sorted({a for r in actual for a in r["axioms"]}),
        }
        if owner is None:
            result["modules"] = len(self.owners)
            result["allowed_axioms"] = sorted(self.allowed_axioms)
        else:
            result["module"] = owner
        return result

    @staticmethod
    def equal_summary(actual, computed):
        adjusted = {k: sorted(v) if k in {"allowed_axioms", "distinct_axioms"} else v
                    for k, v in actual.items()}
        return adjusted == computed

    def finish(self):
        require(self.total is not None, "Missing final TOTAL row")
        require(set(self.public) == set(self.required), "Incomplete required public inventory")
        require(set(self.origins) == self.owners, "Incomplete seven-origin summaries")
        require(set(self.required) <= set(self.actual), "Required head missing from actual origins")
        for name, public in self.public.items():
            actual = self.actual[name]
            require(actual["exported"] and not actual["private"] and actual["required_public"],
                    "Required head is not actually public/exported")
            for key in ("module", "kind", "type_fingerprint", "type_sha256", "raw_type_sha256"):
                require(public[key] == actual[key], "Public/actual type or owner mismatch")
        definitions = {n for n, row in self.actual.items() if row["kind"] == "definition"}
        require(set(self.contracts) == definitions,
                "Definition-body rows do not exactly cover every actual explicit/generated definition")
        for name, body in self.contracts.items():
            require(body["module"] == self.actual[name]["module"], "Definition-body owner differs")
        for owner in self.owners:
            computed = self.computed_counts(owner)
            require(computed["declarations"] > 0, "Empty actual origin")
            require(self.equal_summary(self.origins[owner], computed),
                    "Origin summary does not match its complete declaration inventory")
        computed = self.computed_counts()
        require(self.equal_summary(self.total, computed),
                "TOTAL does not match complete inventories/recursive axioms")
        for key, expected in self.expected["counts"].items():
            require(computed[key] == expected, "Pinned explicit inventory count differs")
        return {
            "structural_status": "passed",
            "acceptance_status": "PENDING_EXTERNAL_EXECUTION_AND_MATHEMATICAL_REVIEW",
            "scope": "One complete supplied log, all structured rows; no sampling or source-only inference.",
            "record_counts": dict(sorted(self.record_counts.items())),
            "non_audit_lines": self.non_audit_lines,
            "computed_total": computed,
            "complete_public_inventory": [self.public[n] for n in sorted(self.public)],
            "complete_definition_body_inventory": [self.contracts[n] for n in sorted(self.contracts)],
            "complete_actual_origin_inventory": [self.actual[n] for n in sorted(self.actual)],
            "origin_summaries": [self.origins[n] for n in sorted(self.origins)],
            "unresolved_execution_gates": self.expected["unresolved_execution_gates"],
            "manual_contract_checklist": self.expected["manual_contract_checklist"],
        }


def inspect_log(path, expected, max_input, max_uncompressed, max_row):
    before = digest_file(path, max_input)
    with path.open("rb") as probe:
        compressed = probe.read(2) == b"\x1f\x8b"
    audit, count, line_number = AuditRows(expected), 0, 0
    opener = gzip.open if compressed else open
    with opener(path, "rb") as stream:
        while True:
            data = stream.readline(max_row + 1)
            if not data:
                break
            line_number += 1
            count += len(data)
            require(len(data) <= max_row and count <= max_uncompressed, "Audit log exceeds read budget")
            terminated = data.endswith(b"\n")
            text = data.decode("utf-8").rstrip("\r\n")
            audit.add_line(text, line_number, terminated=terminated)
    require(digest_file(path, max_input) == before, "Audit log changed during review")
    report = audit.finish()
    report.update(
        audit_log={"path": str(path), "sha256": before, "gzip": compressed,
                   "encoded_bytes": path.stat().st_size, "uncompressed_bytes": count,
                   "lines": line_number},
        audit_source=expected["audit"],
        implementation_sources=expected["implementation_sources"],
        contribution_manifest=expected["contribution_manifest"],
        expectations_sha256=EXPECTATIONS_SHA256,
        read_budgets={"max_encoded_bytes": max_input, "max_uncompressed_bytes": max_uncompressed,
                      "max_line_bytes": max_row})
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--expectations", required=True, type=Path)
    parser.add_argument("--log", required=True, type=Path)
    parser.add_argument("--max-input-mib", type=int, default=1024)
    parser.add_argument("--max-uncompressed-mib", type=int, default=4096)
    parser.add_argument("--max-row-mib", type=int, default=256)
    args = parser.parse_args()
    require(0 < args.max_input_mib <= 4096 and 0 < args.max_uncompressed_mib <= 16384 and
            0 < args.max_row_mib <= 512, "Invalid bounded-reader limits")
    expected = load_expectations(args.expectations)
    report = inspect_log(args.log, expected, args.max_input_mib * 1024**2,
                         args.max_uncompressed_mib * 1024**2, args.max_row_mib * 1024**2)
    print(json.dumps(report, indent=2, sort_keys=True))


if __name__ == "__main__":
    try:
        main()
    except Exception as error:
        print(json.dumps({"structural_status": "failed", "acceptance_status": "NOT_ACCEPTED",
                          "error": type(error).__name__, "message": str(error)[:1000]}),
              file=sys.stderr)
        raise SystemExit(2)
