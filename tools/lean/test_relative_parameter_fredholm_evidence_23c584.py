#!/usr/bin/env python3
"""Focused receiver format/provenance tests; no Lean, GitHub, or network access."""
import copy
import importlib.util
import io
import json
from pathlib import Path
import tempfile
import unittest
from unittest import mock

HERE = Path(__file__).resolve().parent
SPEC = importlib.util.spec_from_file_location("fredholm_receiver", HERE / "relative_parameter_fredholm_evidence_23c584.py")
R = importlib.util.module_from_spec(SPEC)
SPEC.loader.exec_module(R)
PREP = HERE.parent.parent / "docs/validation/relative-continuation-fredholm-23c584/evidence-preparation"
REQUEST = R.decode_json((PREP / "verification-request.template.json").read_bytes())
INVENTORY_RAW = (PREP / "expected-42-root-audit-heads.json").read_bytes()
INVENTORY = R.decode_json(INVENTORY_RAW)
FORMATS = {row["module"].rsplit(".", 1)[1]: row for row in REQUEST["audit_inventory"]["formats"]}
EXPECTED = {row["module"]: row for row in INVENTORY["audits"]}
DIGEST = "1" * 64


def json_line(tag, value):
    return "Audit.lean:1:0: info: " + tag + " " + json.dumps(value, ensure_ascii=False) + "\n"


def fixture(short, change=None, type_text=None):
    """Use the exact six pinned auditor layouts, including private generated rows."""
    fmt = FORMATS[short]
    heads = EXPECTED[fmt["module"]]["heads"]
    required = {head["name"]: head for head in heads}
    compact = short == "CompactAudit"
    raw = short in ("RawSectionAudit", "MovingAudit")
    active = short == "MovingRegularAttachmentAudit"
    rows = []
    for owner in fmt["expected_origins"]:
        names = [name for name in required if fmt["required_origins"][name] == owner]
        names = ["_private." + owner + ".0.helper"] + names
        for name in names:
            needed = name in required
            kind = required[name]["kind"] if needed else "definition"
            row = {"name": name, "module": owner, "private": not needed, "axioms": ["Classical.choice"]}
            if not compact:
                row.update(kind=kind, required_public=needed)
            if raw:
                row["required_type"] = "Expr.const Name[" + name + "] []" if needed else None
            elif not compact:
                row.update(exported=needed, level_parameters=[], type_fingerprint=17,
                           type="∀ (x : Nat), x = x")
            if active and needed and kind == "definition":
                row["definition_body"] = 'fun x => ("RELATIVE_ACTIVE_MOVING_ORIGIN \\n", x)'
            rows.append(row)
    if change:
        change(rows)
    text = ""
    for owner in fmt["expected_origins"]:
        owned = [row for row in rows if row["module"] == owner]
        for row in owned:
            text += json_line(fmt["row_tag"], row)
            if compact and row["name"] in required:
                text += "Audit.lean:1:0: info: " + fmt["type_tag"] + " " + (
                    type_text or "Expr.forallE x (Expr.const Nat [])\n(Expr.app (Expr.const Eq []) (Expr.bvar 0))\n")
                if not text.endswith("\n"):
                    text += "\n"
        summary = {"module": owner, "declarations": len(owned)}
        if compact:
            text += "Audit.lean:1:0: info: " + fmt["origin_tag"] + " " + owner + ": " + str(len(owned)) + "\n"
        else:
            summary["private"] = sum(row["private"] for row in owned)
            if not raw:
                summary["exported"] = sum(row["exported"] for row in owned)
            if not active:
                summary["required_public"] = sum(row["name"] in required for row in owned)
            if not raw and not active:
                summary.update(allowed_axioms=sorted(R.STD3), distinct_axioms=["Classical.choice"])
            text += json_line(fmt["origin_tag"], summary)
    if fmt.get("summary_tag"):
        summary = {"modules" if active else "origins": len(fmt["expected_origins"]),
                   "declarations": len(rows), "required_public": len(required),
                   "distinct_axioms": ["Classical.choice"]}
        if not compact:
            summary["private"] = sum(row["private"] for row in rows)
        if active:
            summary.update(exported=sum(row["exported"] for row in rows), allowed_axioms=sorted(R.STD3))
        text += json_line(fmt["summary_tag"], summary)
    return text.encode()


class AuditFormats(unittest.TestCase):
    def check_fixture(self, short, raw=None, maximum=4 * 1024**2):
        fmt = FORMATS[short]
        with tempfile.TemporaryDirectory() as directory:
            path = Path(directory) / "audit.log"
            path.write_bytes(raw if raw is not None else fixture(short))
            return R.check_audit(path, fmt, EXPECTED[fmt["module"]], maximum)

    def test_all_six_layouts_and_68_checks(self):
        results = [self.check_fixture(short) for short in FORMATS]
        self.assertEqual(sum(r["origin_count"] for r in results), 37)
        contracts = [c for result in results for c in result["contracts"]]
        self.assertEqual(len(contracts), 68)
        self.assertEqual(len({c["head"] for c in contracts}), 65)
        self.assertTrue(all(result["private_count"] > 0 for result in results))

    def test_actual_native_bare_information_messages(self):
        for short in FORMATS:
            with self.subTest(audit=short):
                raw = fixture(short).replace(b"Audit.lean:1:0: info: ", b"")
                self.assertEqual(len(self.check_fixture(short, raw)["contracts"]),
                                 len(EXPECTED[FORMATS[short]["module"]]["heads"]))

    def test_named_diagnostics_are_rejected(self):
        for diagnostic in ("warning[linter.unusedVariables]", "error[unknownConstant]"):
            with self.subTest(diagnostic=diagnostic):
                with self.assertRaisesRegex(R.VerificationError, "Compiler error/warning"):
                    self.check_fixture("RawSectionAudit",
                        (diagnostic + ": issue\n").encode() + fixture("RawSectionAudit"))

    def test_complete_multiline_compact_type_and_span(self):
        raw = fixture("CompactAudit")
        result = self.check_fixture("CompactAudit", raw)
        value = result["contracts"][0]
        self.assertIn("\n(Expr.app", value["complete_type"])
        span = value["raw_span"]
        self.assertEqual(R.sha(raw[span["start_byte"]:span["end_byte"]]), span["raw_sha256"])
        self.assertIn(b"RELATIVE_COMPACT_FREDHOLM_TYPE", raw[span["start_byte"]:span["end_byte"]])

    def test_long_json_record_is_not_a_64k_excerpt(self):
        long_type = "Expr.forallE " + "x" * 150000 + " END_FULL_TYPE"
        def change(rows):
            next(r for r in rows if r.get("required_public"))["required_type"] = long_type
        value = self.check_fixture("RawSectionAudit", fixture("RawSectionAudit", change))
        self.assertEqual(value["contracts"][0]["complete_type"], long_type)

    def test_active_definition_bodies_keep_quoted_markers(self):
        value = self.check_fixture("MovingRegularAttachmentAudit")
        bodies = [c["complete_definition_body"] for c in value["contracts"] if "complete_definition_body" in c]
        self.assertEqual(len(bodies), 3)
        self.assertTrue(all("RELATIVE_ACTIVE_MOVING_ORIGIN" in body for body in bodies))

    def test_missing_required_head_even_with_recomputed_counts_fails(self):
        def change(rows):
            del rows[next(i for i, row in enumerate(rows) if row.get("required_public"))]
        with self.assertRaisesRegex(R.VerificationError, "Missing expected required head"):
            self.check_fixture("MovingAudit", fixture("MovingAudit", change))

    def test_missing_private_row_without_counter_change_fails(self):
        raw = fixture("RawSectionAudit")
        lines = raw.splitlines(keepends=True)
        raw = b"".join(line for line in lines if not (b"_private." in line and b"AXIOMS" in line))
        with self.assertRaisesRegex(R.VerificationError, "Incomplete actual-origin"):
            self.check_fixture("RawSectionAudit", raw)

    def test_custom_axiom_fails(self):
        def change(rows):
            rows[0]["axioms"].append("User.fredholm_assumption")
        with self.assertRaisesRegex(R.VerificationError, "Unexpected recursive axiom"):
            self.check_fixture("MovingAudit", fixture("MovingAudit", change))

    def test_missing_type_on_nonrequired_typed_row_fails(self):
        def change(rows):
            del rows[0]["type"]
        with self.assertRaisesRegex(R.VerificationError, "Incomplete full typed"):
            self.check_fixture("CompactSelectedAudit", fixture("CompactSelectedAudit", change))

    def test_missing_active_definition_body_fails(self):
        def change(rows):
            del next(row for row in rows if "definition_body" in row)["definition_body"]
        with self.assertRaisesRegex(R.VerificationError, "definition-body inventory"):
            self.check_fixture("MovingRegularAttachmentAudit", fixture("MovingRegularAttachmentAudit", change))

    def test_unterminated_multiline_type_fails(self):
        fmt = FORMATS["CompactAudit"]
        raw = (fmt["type_tag"] + " Expr.forallE\nExpr.const Nat []\n").encode()
        with self.assertRaisesRegex(R.VerificationError, "Truncated Compact TYPE"):
            list(R.audit_events(io.BytesIO(raw), fmt, 1024))

    def test_foreign_boundary_inside_multiline_type_fails(self):
        fmt = FORMATS["CompactAudit"]
        raw = (fmt["type_tag"] + " Expr.const Nat []\nRELATIVE_ACTIVE_MOVING_SUMMARY {}\n").encode()
        with self.assertRaisesRegex(R.VerificationError, "Unknown or foreign"):
            list(R.audit_events(io.BytesIO(raw), fmt, 1024))

    def test_error_or_warning_anywhere_in_audit_fails(self):
        for diagnostic in ("error", "warning"):
            with self.subTest(diagnostic=diagnostic):
                with self.assertRaisesRegex(R.VerificationError, "Compiler error/warning"):
                    self.check_fixture("RawSectionAudit",
                        fixture("RawSectionAudit") + ("Audit.lean:9:0: " + diagnostic + ": issue\n").encode())

    def test_compact_type_attached_to_wrong_declaration_fails(self):
        raw = fixture("CompactAudit")
        tag = FORMATS["CompactAudit"]["type_tag"].encode()
        rows = raw.splitlines(keepends=True)
        index = next(i for i, row in enumerate(rows) if tag in row)
        rows[index - 1], rows[index] = rows[index], rows[index - 1]
        with self.assertRaises(R.VerificationError):
            self.check_fixture("CompactAudit", b"".join(rows))

    def test_record_limit_fails_instead_of_truncating(self):
        fmt = FORMATS["RawSectionAudit"]
        with self.assertRaisesRegex(R.VerificationError, "Oversized complete audit line"):
            list(R.audit_events(io.BytesIO(fixture("RawSectionAudit")), fmt, 100))

    def test_duplicate_json_keys_fail(self):
        with self.assertRaisesRegex(R.VerificationError, "Duplicate JSON"):
            R.decode_json('{"name":"first","name":"second"}')


class FreshProvenance(unittest.TestCase):
    def setUp(self):
        self.roots = [R.PREFIX + "RawSection", R.PREFIX + "Moving"]
        self.workspace = "/home/runner/work/repo/repo"
        self.fresh = self.workspace + "/.lean-ci/runs/123/strict"
        self.stem = R.root_stem(self.roots[0])
        self.path = self.fresh + "/" + self.stem + ".olean"
        self.outputs = {"strict/" + self.stem + ".olean": DIGEST}

    def test_earlier_exact_fresh_output_passes(self):
        self.assertEqual(R.verify_imports({self.path: DIGEST}, self.roots,
                         self.fresh, self.outputs, {}), {self.path: DIGEST})

    def test_same_hash_in_cache_does_not_authorize_owned_import(self):
        cached = self.workspace + "/.lake/build/lib/lean/" + self.stem + ".olean"
        with self.assertRaises(R.VerificationError):
            R.verify_imports({cached: DIGEST}, self.roots, self.fresh, self.outputs, {})

    def test_future_owned_output_does_not_pass(self):
        with self.assertRaisesRegex(R.VerificationError, "future"):
            R.verify_imports({self.path: DIGEST}, self.roots, self.fresh, {}, {})

    def test_private_companion_must_also_be_fresh(self):
        with self.assertRaises(R.VerificationError):
            R.verify_imports({self.path + ".private": DIGEST}, self.roots, self.fresh, self.outputs, {})

    def test_borrowed_owned_private_family_fails(self):
        relative = self.stem + ".olean.private"
        inherited = {"owned_roots": self.roots, "inputs_stable": True, "acceptance": "dependency-progress-only",
                     "borrowed": {self.fresh + "/" + relative: {
                         "source": self.workspace + "/.lake/build/lib/lean/" + relative, "sha256": DIGEST}}}
        with self.assertRaisesRegex(R.VerificationError, "Owned output family"):
            R.verify_borrowed(inherited, self.roots, self.fresh, self.workspace)

    def test_unrecorded_unowned_fresh_import_fails(self):
        path = self.fresh + "/JainFirst/Other.olean"
        with self.assertRaisesRegex(R.VerificationError, "Unrecorded borrowed"):
            R.verify_imports({path: DIGEST}, self.roots, self.fresh, self.outputs, {})


class DisabledExecution(unittest.TestCase):
    def test_expected_inventory_is_exact_independent_copy(self):
        self.assertEqual(R.sha(INVENTORY_RAW), R.INVENTORY_SHA)

    def test_disabled_request_never_accesses_api_or_creates_output(self):
        with tempfile.TemporaryDirectory() as directory, mock.patch.object(R, "GitHub") as api:
            output = Path(directory) / "never-created"
            with self.assertRaisesRegex(R.VerificationError, "Execution disabled"):
                R.main(["--request", str(PREP / "verification-request.template.json"), "--output", str(output)])
            api.assert_not_called()
            self.assertFalse(output.exists())

    def test_enabling_without_provider_identity_is_insufficient(self):
        request = copy.deepcopy(REQUEST)
        request["enabled"] = True
        with self.assertRaisesRegex(R.VerificationError, "Missing positive provider"):
            R.validate_request(request, INVENTORY_RAW)

    def test_changed_controller_is_rejected(self):
        request = copy.deepcopy(REQUEST)
        request["enabled"] = True
        request["unchanged_sources"]["git_blobs"]["tools/lean/ci.py"] = "0" * 40
        with self.assertRaisesRegex(R.VerificationError, "Controller/gate"):
            R.validate_request(request, INVENTORY_RAW)


if __name__ == "__main__":
    unittest.main()
