#!/usr/bin/env python3
"""Synthetic integrity tests only; these fixtures are not Lean execution evidence."""
from __future__ import annotations

import copy
import gzip
import json
from pathlib import Path
import tempfile
import unittest

import check_executed_audit as checker


HERE = Path(__file__).resolve().parent
EXPECTED = checker.load_expectations(HERE / "executed-audit-expectations.json")
NS = "JainFirst.Unconditional.HomotopyCompositionPreglue"


def complete_fixture():
    public, bodies, actual = [], [], []
    for number, item in enumerate(EXPECTED["required"], 1):
        name, owner, kind = item["name"], item["owner"], item["kind"]
        type_fields = {"type_fingerprint": number, "type": "synthetic closed type of " + name,
                       "raw_type": "synthetic raw Expr for " + name}
        public.append(("PUBLIC", {"name": name, "module": owner, "kind": kind,
                                  "level_parameters": [], **type_fields}))
        actual.append({"name": name, "module": owner, "kind": kind, "private": False,
                       "exported": True, "required_public": True, "unsafe": False,
                       "partial": False, "axioms": ["propext"], **type_fields})
        if kind == "definition":
            bodies.append(("CONTRACT", {"name": name, "module": owner,
                "body_fingerprint": number, "body": "synthetic body " + name,
                "raw_body": "synthetic raw body " + name}))
    generated = [
        ("_private." + NS + ".NativeFiniteness.0.syntheticCompleteSpace",
         NS + ".NativeFiniteness", "definition", True, False),
        (NS + ".OriginalSelectedFibreInputs.syntheticTheorem",
         NS + ".Application", "theorem", False, True),
        (NS + ".SelectedOrderedPacket.rec", NS + ".SelectedLimits", "recursor", False, True),
    ]
    for number, (name, owner, kind, private, exported) in enumerate(generated, 101):
        actual.append({"name": name, "module": owner, "kind": kind, "private": private,
            "exported": exported, "required_public": False, "unsafe": False, "partial": False,
            "type_fingerprint": number, "type": "synthetic generated type " + name,
            "raw_type": "synthetic generated Expr " + name, "axioms": ["Classical.choice", "Quot.sound"]})
        if kind == "definition":
            bodies.append(("CONTRACT", {"name": name, "module": owner,
                "explicit_contract": False, "body_fingerprint": number,
                "body": "synthetic generated body", "raw_body": "synthetic generated body Expr"}))

    def summary(owner=None):
        declarations = [x for x in actual if owner is None or x["module"] == owner]
        explicit = [x for x in EXPECTED["required"] if owner is None or x["owner"] == owner]
        result = {"declarations": len(declarations),
            "private": sum(x["private"] for x in declarations),
            "exported": sum(x["exported"] for x in declarations),
            "required_public": len(explicit),
            "required_theorems": sum(x["kind"] == "theorem" for x in explicit),
            "required_definitions": sum(x["kind"] == "definition" for x in explicit),
            "required_inductives": sum(x["kind"] == "inductive" for x in explicit),
            "required_constructors": sum(x["kind"] == "constructor" for x in explicit),
            "contract_definitions": sum(x["kind"] == "definition" for x in explicit),
            "distinct_axioms": sorted({a for x in declarations for a in x["axioms"]})}
        if owner is None:
            result.update(modules=7, allowed_axioms=EXPECTED["allowed_axioms"])
        else:
            result["module"] = owner
        return result

    return [*public, *bodies, *(("AXIOMS", x) for x in actual),
            *(("ORIGIN", summary(owner)) for owner in EXPECTED["owners"]), ("TOTAL", summary())]


def encoded(records, timestamp=False):
    prefix = "2026-12-10T00:00:00.0000000Z " if timestamp else ""
    return "".join(prefix + checker.PREFIX + tag + " " + json.dumps(row) + "\n"
                   for tag, row in records).encode()


def inspect(records):
    audit = checker.AuditRows(EXPECTED)
    for line, (tag, row) in enumerate(records, 1):
        audit.add_line(checker.PREFIX + tag + " " + json.dumps(row), line)
    return audit.finish()


class CompleteAuditEvidenceTests(unittest.TestCase):
    def test_complete_all_heads_generated_bodies_and_summaries(self):
        report = inspect(complete_fixture())
        self.assertEqual(len(report["complete_public_inventory"]), 54)
        self.assertEqual(len(report["complete_actual_origin_inventory"]), 57)
        self.assertEqual(len(report["complete_definition_body_inventory"]), 17)
        self.assertEqual(report["computed_total"]["required_theorems"], 26)
        self.assertFalse(report["unresolved_execution_gates"]["final_acceptance"])
        self.assertEqual(report["acceptance_status"],
                         "PENDING_EXTERNAL_EXECUTION_AND_MATHEMATICAL_REVIEW")

    def test_gzip_and_timestamp_reader_keeps_the_complete_inventory(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "audit.log.gz"
            path.write_bytes(gzip.compress(encoded(complete_fixture(), timestamp=True)))
            report = checker.inspect_log(path, EXPECTED, 2**20, 2**20, 2**20)
            self.assertTrue(report["audit_log"]["gzip"])
            self.assertEqual(report["record_counts"]["PUBLIC"], 54)
            self.assertEqual(report["record_counts"]["ORIGIN"], 7)
            self.assertEqual(report["record_counts"]["TOTAL"], 1)

    def test_missing_public_head_rejected(self):
        rows = complete_fixture()
        del rows[next(i for i, (tag, _) in enumerate(rows) if tag == "PUBLIC")]
        with self.assertRaises(checker.CheckFailure):
            inspect(rows)

    def test_missing_private_generated_body_rejected(self):
        rows = [(tag, row) for tag, row in complete_fixture()
                if not (tag == "CONTRACT" and row.get("explicit_contract") is False)]
        with self.assertRaises(checker.CheckFailure):
            inspect(rows)

    def test_public_and_actual_full_type_must_agree(self):
        rows = complete_fixture()
        next(row for tag, row in rows if tag == "PUBLIC")["raw_type"] += " changed"
        with self.assertRaises(checker.CheckFailure):
            inspect(rows)

    def test_unexpected_axiom_and_unsafe_flags_rejected(self):
        for mutation in ("axiom", "unsafe", "partial"):
            rows = complete_fixture()
            row = next(row for tag, row in rows if tag == "AXIOMS")
            if mutation == "axiom":
                row["axioms"].append("sorryAx")
            else:
                row[mutation] = True
            with self.subTest(mutation=mutation), self.assertRaises(checker.CheckFailure):
                inspect(rows)

    def test_duplicate_actual_declaration_rejected(self):
        rows = complete_fixture()
        duplicate = copy.deepcopy(next(item for item in rows if item[0] == "AXIOMS"))
        rows.insert(-1, duplicate)
        with self.assertRaises(checker.CheckFailure):
            inspect(rows)

    def test_missing_origin_and_forged_total_rejected(self):
        for mutation in ("origin", "total"):
            rows = complete_fixture()
            if mutation == "origin":
                del rows[next(i for i, (tag, _) in enumerate(rows) if tag == "ORIGIN")]
            else:
                rows[-1][1]["declarations"] += 1
            with self.subTest(mutation=mutation), self.assertRaises(checker.CheckFailure):
                inspect(rows)

    def test_missing_total_and_mixed_executions_rejected(self):
        with self.assertRaises(checker.CheckFailure):
            inspect(complete_fixture()[:-1])
        with self.assertRaises(checker.CheckFailure):
            inspect(complete_fixture() + complete_fixture())

    def test_rendered_omission_rejected(self):
        rows = complete_fixture()
        next(row for tag, row in rows if tag == "CONTRACT")["body"] = "⋯"
        with self.assertRaises(checker.CheckFailure):
            inspect(rows)

    def reject_pretty_fallback_in_every_emitted_field(self, prefix):
        selectors = (
            ("PUBLIC", "type", lambda row: True),
            ("CONTRACT", "body", lambda row: "explicit_contract" not in row),
            ("AXIOMS", "type", lambda row: not row["required_public"]),
            ("CONTRACT", "body", lambda row: row.get("explicit_contract") is False),
        )
        for tag, field, predicate in selectors:
            rows = complete_fixture()
            row = next(row for actual_tag, row in rows
                       if actual_tag == tag and predicate(row))
            row[field] = prefix + " synthetic printer exception"
            with self.subTest(tag=tag, field=field, name=row["name"]):
                with self.assertRaisesRegex(checker.CheckFailure, "pretty-printer fallback"):
                    inspect(rows)

    def test_failed_pretty_print_prefix_rejected(self):
        self.reject_pretty_fallback_in_every_emitted_field(
            "failed to pretty print expression")

    def test_raw_pretty_print_fallback_prefix_rejected(self):
        self.reject_pretty_fallback_in_every_emitted_field(
            "[Error pretty printing expression:")

    def test_json_duplicate_keys_and_unknown_fields_rejected(self):
        audit = checker.AuditRows(EXPECTED)
        with self.assertRaises(checker.CheckFailure):
            audit.add_line(checker.PREFIX + 'TOTAL {"modules":7,"modules":7}', 1)
        rows = complete_fixture()
        rows[0][1]["unreviewed_extra_field"] = True
        with self.assertRaises(checker.CheckFailure):
            inspect(rows)

    def test_unterminated_row_unsupported_prefix_and_diagnostic_rejected(self):
        tag, row = complete_fixture()[0]
        text = checker.PREFIX + tag + " " + json.dumps(row)
        for line, terminated in ((text, False), ("unknown prefix " + text, True),
                                 ("error: declaration uses sorry", True)):
            with self.subTest(line=line[:40]), self.assertRaises(checker.CheckFailure):
                checker.AuditRows(EXPECTED).add_line(line, 1, terminated=terminated)

    def test_bounded_reader_rejects_long_rows(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "audit.log"
            path.write_bytes(encoded(complete_fixture()))
            with self.assertRaises(checker.CheckFailure):
                checker.inspect_log(path, EXPECTED, 2**20, 2**20, 64)

    def test_pinned_expectations_bytes_cannot_be_substituted(self):
        with tempfile.TemporaryDirectory() as tmp:
            path = Path(tmp) / "expectations.json"
            path.write_bytes((HERE / "executed-audit-expectations.json").read_bytes() + b"\n")
            with self.assertRaises(checker.CheckFailure):
                checker.load_expectations(path)


if __name__ == "__main__":
    unittest.main(verbosity=2)
