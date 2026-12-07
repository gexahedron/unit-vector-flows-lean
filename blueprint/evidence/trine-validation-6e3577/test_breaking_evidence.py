"""Synthetic third-audit tests; no Lean execution or action acceptance."""
import copy
import json
from pathlib import Path
import unittest

import review_trine_breaking_evidence as third


def rows():
    p = third.PROFILES["index-two-breaking"]
    axioms = []
    for name, (owner, kind) in p["public"].items():
        axioms.append({"name": p["package"] + "." + name, "module": p["package"] + "." + owner,
                       "kind": kind, "private": False, "exported": True, "required_public": True,
                       "type_fingerprint": 123, "axioms": sorted(third.ALLOWED)})
    axioms.append(dict(axioms[0], name="_private.synthetic.generated", private=True,
                       exported=False, required_public=False))
    result = [("AXIOMS", a) for a in axioms]
    result.extend(("PUBLIC", {"name": a["name"], "module": a["module"], "kind": a["kind"],
                              "type_fingerprint": a["type_fingerprint"], "level_parameters": [],
                              "type": "SyntheticNoProofType"})
                  for a in axioms if a["required_public"])
    for owner in sorted({a["module"] for a in axioms}):
        actual = [a for a in axioms if a["module"] == owner]
        summary = {"module": owner, "declarations": len(actual),
                   "private": sum(a["private"] for a in actual),
                   "exported": sum(a["exported"] for a in actual),
                   "required_public": sum(a["required_public"] for a in actual),
                   "distinct_axioms": sorted(third.ALLOWED)}
        for kind, plural in (("theorem", "theorems"), ("definition", "definitions"), ("inductive", "inductives")):
            summary["required_" + plural] = sum(a["required_public"] and a["kind"] == kind for a in actual)
        result.append(("ORIGIN", summary))
    result.append(("TOTAL", {"modules": 3, "declarations": 17, "private": 1,
                              "exported": 16, "required_public": 16, "required_theorems": 13,
                              "required_definitions": 1, "required_inductives": 2,
                              "allowed_axioms": sorted(third.ALLOWED), "distinct_axioms": sorted(third.ALLOWED)}))
    return result


def render(values):
    return "\n".join("synthetic:1:0: info: TRINE_INDEX_TWO_BREAKING_" + kind + " " + json.dumps(row)
                     for kind, row in values).encode()


class BreakingEvidenceTests(unittest.TestCase):
    def test_exact_sixteen_public_census_and_private_generated_row(self):
        result = third.audit_review(render(rows()), third.PROFILES["index-two-breaking"])
        self.assertEqual(result["required_public"], 16)
        self.assertEqual(result["declarations"], 17)
        self.assertEqual(len(result["public_declarations"]), 16)

    def test_unfilled_publication_pins_refuse_to_open_any_artifact(self):
        from unittest.mock import patch
        with patch.dict(third.PROFILES["index-two-breaking"], commit="UNFILLED"), \
                self.assertRaisesRegex(third.Rejected, "Unfilled reviewed breaking source/control pins"):
            third.review(Path("never-opened.zip"), {}, "index-two-breaking")

    def test_missing_public_census_and_allowed_axioms_cannot_downgrade(self):
        values = [(kind, row) for kind, row in rows() if kind != "PUBLIC"]
        next(row for kind, row in values if kind == "TOTAL").pop("allowed_axioms")
        with self.assertRaisesRegex(third.Rejected, "Wrong fixed TOTAL audit schema"):
            third.audit_review(render(values), third.PROFILES["index-two-breaking"])

    def test_all_third_audit_fields_are_mandatory(self):
        original = rows()
        for index, (kind, row) in enumerate(original):
            for key in row:
                changed = copy.deepcopy(original)
                changed[index][1].pop(key)
                with self.subTest(kind=kind, field=key):
                    with self.assertRaisesRegex(third.Rejected, "Wrong fixed .* audit schema"):
                        third.audit_review(render(changed), third.PROFILES["index-two-breaking"])

    def test_foreign_axiom_in_private_origin_is_rejected(self):
        values = rows()
        next(row for kind, row in values if kind == "AXIOMS" and row["private"])["axioms"].append("sorryAx")
        with self.assertRaisesRegex(third.Rejected, "Nonstandard recursive axiom"):
            third.audit_review(render(values), third.PROFILES["index-two-breaking"])

    def test_reviewed_third_and_inherited_selection_bytes_match_fixed_profile(self):
        repo = Path(__file__).resolve().parents[2] / "repo"
        p = third.PROFILES["index-two-breaking"]
        expected = dict(third.INHERITED_SOURCES)
        expected.update({p["package"].replace(".", "/") + "/" + name + ".lean": digest
                         for name, digest in p["sources"].items()})
        expected[p["manifest"]] = p["manifest_sha256"]
        for path, digest in expected.items():
            self.assertEqual(third.file_sha(repo / path), digest, path)


if __name__ == "__main__":
    unittest.main()
