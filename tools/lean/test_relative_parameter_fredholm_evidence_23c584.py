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
INVENTORY_RAW = (PREP / "expected-43-root-audit-heads.json").read_bytes()
INVENTORY = R.decode_json(INVENTORY_RAW)
FORMATS = {row["module"].rsplit(".", 1)[1]: row for row in REQUEST["audit_inventory"]["formats"]}
EXPECTED = {row["module"]: row for row in INVENTORY["audits"]}
DIGEST = "1" * 64


def json_line(tag, value):
    return "Audit.lean:1:0: info: " + tag + " " + json.dumps(value, ensure_ascii=False) + "\n"


def dag_text(nodes, root=None, pretty=False):
    """Synthetic complete wire values, never kernel or source evidence."""
    graph = {"schema": "lean-expr-dag-v1", "root": len(nodes) - 1 if root is None else root,
             "nodes": nodes, "roundtrip": True}
    return json.dumps(graph, ensure_ascii=False, indent=2 if pretty else None,
                      separators=None if pretty else (",", ":"))


def dag_type(name, pretty=False):
    return dag_text([["name.anonymous"], ["string", name], ["name.str", 0, 1],
                     ["expr.const", 2, []]], pretty=pretty)


def dag_literal(value):
    return dag_text([["string", value], ["expr.litStr", 0]])


def canonical_fixture(nodes, root=None):
    """Fixture-only postorder emitter; every numeric field is a child reference.

    This does not use the receiver's schemas or validation. Invalid cases mutate
    the completed wire graph after this small independent fixture constructor.
    """
    emitted, interned, memo = [], {}, {}

    def visit(index):
        if index in memo:
            return memo[index]
        def item(value):
            if type(value) is int:
                return visit(value)
            if isinstance(value, list):
                return [item(v) for v in value]
            return value
        row = [nodes[index][0]] + [item(v) for v in nodes[index][1:]]
        key = json.dumps(row, ensure_ascii=False, separators=(",", ":"))
        if key not in interned:
            interned[key] = len(emitted)
            emitted.append(row)
        memo[index] = interned[key]
        return memo[index]

    root = visit(len(nodes) - 1 if root is None else root)
    return dag_text(emitted, root)


def binder_fixture(name="x", binder="default", nondep=None):
    nodes = [["name.anonymous"], ["string", name], ["name.str", 0, 1],
             ["level.zero"], ["expr.sort", 3], ["expr.bvar", "0"]]
    nodes.append(["expr.lam", 2, 4, 5, binder] if nondep is None
                 else ["expr.letE", 2, 4, 4, 5, nondep])
    return dag_text(nodes)


def payload_fixture():
    """Every accepted constructor, including ordered duplicate metadata entries."""
    rows = []
    def add(*row):
        rows.append(list(row))
        return len(rows) - 1
    anonymous = add("name.anonymous")
    text = add("string", "full carrier \u03bb \u03a9 \U0001f642 \u22ef ...\u0000")
    label = add("string", "x")
    name = add("name.str", anonymous, label)
    number = add("name.num", name, "900719925474099312345678901234567890")
    raw = add("substring.raw", text, "9999999999999999999999999", "0")
    none = add("source.none")
    original = add("source.original", raw, "9007199254740993", raw, "0")
    synthetic = add("source.synthetic", "10", "0", False)
    missing = add("syntax.missing")
    namespace = add("preresolved.namespace", number)
    declaration = add("preresolved.decl", name, [text, label])
    atom = add("syntax.atom", synthetic, text)
    identifier = add("syntax.ident", original, raw, number, [namespace, declaration])
    syntax = add("syntax.node", none, name, [missing, atom, identifier])
    data = [add("data.string", text), add("data.bool", False), add("data.name", number),
            add("data.nat", "900719925474099312345678901234567890"),
            add("data.int", "-900719925474099312345678901234567890"),
            add("data.syntax", syntax)]
    entries = [[name, value] for value in data]
    entries.append(entries[0][:])
    metadata = add("metadata", entries)
    zero = add("level.zero")
    successor = add("level.succ", zero)
    parameter = add("level.param", number)
    maximum = add("level.max", successor, parameter)
    imax = add("level.imax", maximum, zero)
    sort = add("expr.sort", imax)
    constant = add("expr.const", name, [maximum, imax])
    bvar = add("expr.bvar", "0")
    lam = add("expr.lam", name, sort, bvar, "instImplicit")
    forall = add("expr.forallE", number, sort, bvar, "strictImplicit")
    literal_nat = add("expr.litNat", "900719925474099312345678901234567890")
    literal_string = add("expr.litStr", text)
    let = add("expr.letE", name, sort, literal_string, bvar, False)
    projection = add("expr.proj", number, "9007199254740993", let)
    body = constant
    for child in (lam, forall, literal_nat, literal_string, projection):
        body = add("expr.app", body, child)
    add("expr.mdata", metadata, body)
    return canonical_fixture(rows)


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
                row["required_type"] = dag_type(name) if needed else None
            elif not compact:
                row.update(exported=needed, level_parameters=[], type_fingerprint=17,
                           type=dag_type("Fixture.Type"))
            if active and needed and kind == "definition":
                row["definition_body"] = dag_literal('fun x => ("RELATIVE_ACTIVE_MOVING_ORIGIN \\n", x)')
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
                    type_text or dag_type("Compact.Type", pretty=True))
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

    def test_all_six_layouts_and_70_checks(self):
        results = [self.check_fixture(short) for short in FORMATS]
        self.assertEqual(sum(r["origin_count"] for r in results), 38)
        contracts = [c for result in results for c in result["contracts"]]
        self.assertEqual(len(contracts), 70)
        self.assertEqual(len({c["head"] for c in contracts}), 67)
        self.assertTrue(all(result["private_count"] > 0 for result in results))

    def test_positive_packet_head_keeps_full_type_and_owned_origin(self):
        value = self.check_fixture("MovingAudit")
        name = "JainFirst.Unconditional.RelativeContinuationFredholm.exists_retainedMovingCoefficientPacket_native_fredholm_onto"
        contract = next(row for row in value["contracts"] if row["head"] == name)
        self.assertEqual(contract["actual_origin"], R.PREFIX + "MovingAttachment")
        self.assertEqual(contract["expected_kind"], "theorem")
        self.assertEqual(contract["complete_type"], dag_type(name))
        self.assertEqual(len(value["contracts"]), 30)

    def test_missing_positive_packet_head_fails_with_recomputed_counts(self):
        name = "JainFirst.Unconditional.RelativeContinuationFredholm.exists_retainedMovingCoefficientPacket_native_fredholm_onto"
        def change(rows):
            rows[:] = [row for row in rows if row["name"] != name]
        with self.assertRaisesRegex(R.VerificationError, "Missing expected required head"):
            self.check_fixture("MovingAudit", fixture("MovingAudit", change))

    def test_indexed_identity_head_keeps_full_type_and_actual_origin(self):
        value = self.check_fixture("MovingRegularAttachmentAudit")
        name = "JainFirst.Unconditional.ContinuationIdentityFace.Selected.exists_indexedZeroSection"
        contract = next(row for row in value["contracts"] if row["head"] == name)
        self.assertEqual(contract["actual_origin"], name.rsplit(".", 1)[0])
        self.assertEqual(contract["expected_kind"], "theorem")
        self.assertEqual(contract["complete_type"], dag_type("Fixture.Type"))
        self.assertEqual(value["origin_count"], 4)

    def test_missing_indexed_identity_head_fails_with_recomputed_counts(self):
        name = "JainFirst.Unconditional.ContinuationIdentityFace.Selected.exists_indexedZeroSection"
        def change(rows):
            rows[:] = [row for row in rows if row["name"] != name]
        with self.assertRaisesRegex(R.VerificationError, "Missing expected required head"):
            self.check_fixture("MovingRegularAttachmentAudit",
                               fixture("MovingRegularAttachmentAudit", change))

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
        self.assertIn("\n", value["complete_type"])
        self.assertEqual(value["complete_type"], dag_type("Compact.Type", pretty=True))
        span = value["raw_span"]
        self.assertEqual(R.sha(raw[span["start_byte"]:span["end_byte"]]), span["raw_sha256"])
        self.assertIn(b"RELATIVE_COMPACT_FREDHOLM_TYPE", raw[span["start_byte"]:span["end_byte"]])

    def test_long_json_record_is_not_a_64k_excerpt(self):
        long_type = dag_literal("x" * 150000 + " END_FULL_TYPE")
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



class LosslessExpressionDags(unittest.TestCase):
    def decode(self, text):
        return R.decode_expr_dag(text, 4 * 1024**2)

    def test_complete_constructor_payloads_and_large_decimal_strings(self):
        text = payload_fixture()
        graph, report = self.decode(text)
        tags = {row[0] for row in graph["nodes"]}
        self.assertEqual(len(tags), 37)  # Every constructor except the three rejected variable forms.
        self.assertEqual(report["schema"], "lean-expr-dag-v1")
        self.assertTrue(report["closed"])
        huge = "900719925474099312345678901234567890"
        self.assertIn(["data.nat", huge], graph["nodes"])
        self.assertIn(["data.int", "-" + huge], graph["nodes"])
        self.assertIn(["expr.litNat", huge], graph["nodes"])
        self.assertEqual(text, dag_text(graph["nodes"], graph["root"]))

    def test_json_escape_spelling_and_key_order_do_not_change_the_graph(self):
        graph = json.loads(payload_fixture())
        other = json.dumps(dict(reversed(list(graph.items()))), ensure_ascii=True, indent=2)
        self.assertTrue(R.equal_expr_dags(payload_fixture(), other, 4 * 1024**2))
        self.assertEqual(self.decode(payload_fixture())[1]["structural_sha256"],
                         self.decode(other)[1]["structural_sha256"])

    def test_literal_ellipsis_and_marker_strings_are_data(self):
        text = dag_literal("... \u22ef RELATIVE_ACTIVE_MOVING_ORIGIN \n")
        graph, _ = self.decode(text)
        self.assertEqual(graph["nodes"][0][1], "... \u22ef RELATIVE_ACTIVE_MOVING_ORIGIN \n")
        def change(rows):
            next(r for r in rows if r.get("required_public"))["required_type"] = text
        result = AuditFormats().check_fixture("RawSectionAudit", fixture("RawSectionAudit", change))
        self.assertEqual(result["contracts"][0]["complete_type"], text)

    def test_binder_names_are_not_alpha_identified(self):
        self.assertFalse(R.equal_expr_dags(binder_fixture("x"), binder_fixture("y"), 10000))

    def test_binder_information_is_not_erased(self):
        self.assertFalse(R.equal_expr_dags(binder_fixture(binder="default"),
                                          binder_fixture(binder="implicit"), 10000))

    def test_let_nondep_is_not_erased(self):
        self.assertFalse(R.equal_expr_dags(binder_fixture(nondep=False),
                                          binder_fixture(nondep=True), 10000))

    def test_metadata_source_information_is_not_erased(self):
        left = payload_fixture()
        right = json.loads(left)
        row = next(row for row in right["nodes"] if row[0] == "source.original")
        row[2] = "9007199254740994"
        self.assertFalse(R.equal_expr_dags(left, json.dumps(right), 4 * 1024**2))
        self.assertNotEqual(self.decode(left)[1]["structural_sha256"],
                            self.decode(json.dumps(right))[1]["structural_sha256"])

    def test_substring_raw_carrier_and_unbounded_offsets_are_preserved(self):
        text = payload_fixture()
        graph, _ = self.decode(text)
        raw = next(row for row in graph["nodes"] if row[0] == "substring.raw")
        self.assertEqual(raw[2:], ["9999999999999999999999999", "0"])
        changed = copy.deepcopy(graph)
        changed["nodes"][raw[1]][1] += " unchanged slice, changed full carrier"
        self.assertFalse(R.equal_expr_dags(text, json.dumps(changed), 4 * 1024**2))

    def test_ordered_duplicate_metadata_entries_are_preserved(self):
        text = payload_fixture()
        graph, _ = self.decode(text)
        row = next(row for row in graph["nodes"] if row[0] == "metadata")
        self.assertEqual(row[1][0], row[1][-1])
        changed = copy.deepcopy(graph)
        other = next(row for row in changed["nodes"] if row[0] == "metadata")
        other[1].reverse()
        self.assertFalse(R.equal_expr_dags(text, canonical_fixture(changed["nodes"], changed["root"]),
                                          4 * 1024**2))

    def test_numeric_name_segments_do_not_become_string_segments(self):
        left = dag_text([["name.anonymous"], ["name.num", 0, "9007199254740993"],
                         ["expr.const", 1, []]])
        right = dag_type("9007199254740993")
        self.assertFalse(R.equal_expr_dags(left, right, 10000))

    def test_every_reference_is_backward_and_has_the_exact_category(self):
        cases = [
            [["level.zero"], ["expr.sort", 1]],
            [["level.zero"], ["expr.sort", 2]],
            [["level.zero"], ["expr.sort", -1]],
            [["level.zero"], ["expr.sort", True]],
            [["string", "not a Level"], ["expr.sort", 0]],
        ]
        for nodes in cases:
            with self.subTest(nodes=nodes), self.assertRaises(R.VerificationError):
                self.decode(dag_text(nodes))

    def test_noncanonical_numeric_tokens_are_rejected(self):
        valid = dag_text([["level.zero"], ["expr.sort", 0]])
        for token in ("0.0", "0e0", "-0", "true", "NaN", "Infinity", "100000000000000000000"):
            with self.subTest(token=token), self.assertRaises(R.VerificationError):
                self.decode(valid.replace('["expr.sort",0]', '["expr.sort",' + token + "]"))
        with self.assertRaises(R.VerificationError):
            self.decode(valid.replace('"root":1', '"root":1.0'))

    def test_semantic_numbers_must_be_canonical_decimal_strings(self):
        for value in (0, True, 1.0, "00", "+1", "-0", "-1", " 1", "1e3"):
            with self.subTest(value=value), self.assertRaises(R.VerificationError):
                self.decode(dag_text([["expr.litNat", value]]))
        graph = json.loads(payload_fixture())
        index = next(i for i, row in enumerate(graph["nodes"]) if row[0] == "data.int")
        for value in ("-0", "+1", "-01", 1, False):
            with self.subTest(value=value), self.assertRaises(R.VerificationError):
                candidate = copy.deepcopy(graph)
                candidate["nodes"][index][1] = value
                self.decode(json.dumps(candidate))

    def test_unknown_or_omitted_constructor_fields_are_rejected(self):
        for nodes in ([["level.zero", "extra"], ["expr.sort", 0]],
                      [["expr.sort"]], [["expr.unknown", "0"]]):
            with self.subTest(nodes=nodes), self.assertRaises(R.VerificationError):
                self.decode(dag_text(nodes))
        for key, value in (("roundtrip", False), ("roundtrip", 1), ("schema", "Lean Expr repr"),
                           ("root", True), ("extra", "hidden payload")):
            graph = json.loads(dag_literal("x"))
            graph[key] = value
            with self.subTest(field=key, value=value), self.assertRaises(R.VerificationError):
                self.decode(json.dumps(graph))
        graph.pop("extra")
        graph.pop("roundtrip")
        with self.assertRaises(R.VerificationError):
            self.decode(json.dumps(graph))

    def test_unreachable_duplicate_and_noncanonical_postorder_nodes_fail(self):
        cases = [
            [["level.zero"], ["expr.litNat", "1"], ["expr.sort", 0]],
            [["level.zero"], ["level.zero"], ["expr.sort", 0]],
            [["expr.litNat", "1"], ["level.zero"], ["expr.sort", 1], ["expr.app", 2, 0]],
        ]
        for nodes in cases:
            with self.subTest(nodes=nodes), self.assertRaises(R.VerificationError):
                self.decode(dag_text(nodes))

    def test_free_meta_sorry_and_loose_bound_variables_fail(self):
        for tag in ("expr.fvar", "expr.mvar"):
            with self.subTest(tag=tag), self.assertRaises(R.VerificationError):
                self.decode(dag_text([["name.anonymous"], [tag, 0]]))
        with self.assertRaises(R.VerificationError):
            self.decode(dag_text([["name.anonymous"], ["level.mvar", 0], ["expr.sort", 1]]))
        with self.assertRaises(R.VerificationError):
            self.decode(dag_type("sorryAx"))
        for index in ("0", "9999999999999999999999999999"):
            with self.subTest(index=index), self.assertRaises(R.VerificationError):
                self.decode(dag_text([["expr.bvar", index]]))
        self.assertTrue(self.decode(binder_fixture())[1]["closed"])

    def test_strings_reject_lone_surrogates_but_keep_unicode_scalars(self):
        for text in ("\ud800", "\udfff"):
            graph = {"schema": "lean-expr-dag-v1", "root": 1,
                     "nodes": [["string", text], ["expr.litStr", 0]], "roundtrip": True}
            with self.subTest(text=ascii(text)), self.assertRaises(R.VerificationError):
                self.decode(json.dumps(graph, ensure_ascii=True))
        self.assertEqual(self.decode(dag_literal("\U0001f642"))[0]["nodes"][0][1], "\U0001f642")

    def test_duplicate_json_keys_and_incomplete_graph_text_fail(self):
        text = dag_literal("data")
        with self.assertRaises(R.VerificationError):
            self.decode(text.replace('"schema":', '"schema":"lean-expr-dag-v1","schema":', 1))
        for candidate in (text[:-1], text + " ...", "Expr.const Nat []", "not JSON"):
            with self.subTest(candidate=candidate), self.assertRaises(R.VerificationError):
                self.decode(candidate)

    def test_deep_shared_expression_is_validated_without_tree_expansion(self):
        nodes = [["expr.litNat", "0"]]
        for index in range(5000):
            nodes.append(["expr.app", index, index])
        graph, report = self.decode(dag_text(nodes))
        self.assertEqual(len(graph["nodes"]), 5001)
        self.assertEqual(report["reference_edges"], 10000)

    def test_node_and_edge_work_bound_is_enforced(self):
        text = dag_type("bound")
        self.assertEqual(self.decode(text)[1]["nodes"] + self.decode(text)[1]["reference_edges"], 7)
        with mock.patch.object(R, "EXPR_DAG_MAX_WORK", 6):
            with self.assertRaisesRegex(R.VerificationError, "work bound"):
                self.decode(text)

    def test_old_rendered_type_format_is_rejected(self):
        fmt = copy.deepcopy(FORMATS["RawSectionAudit"])
        fmt["type_encoding"] = "required_type: full Lean Expr repr JSON string"
        with self.assertRaisesRegex(R.VerificationError, "Unreviewed expression DAG"):
            R.expr_dag_format(fmt)

    def test_independent_86_portable_acceptance_and_rejection_fixtures(self):
        path = PREP.parent / "expr-dag-v1/independent-js/fixtures.json"
        raw = path.read_bytes()
        self.assertEqual(R.sha(raw), "4985f06f2947e3a4cdbc35c84783ad8d7068339135f2222eca272f92470aeaad")
        data = R.decode_json(raw)
        self.assertEqual(data["schema"], "expr-dag-independent-fixtures-v1")
        self.assertEqual(data["wire_grammar_commit"], "3587a02ed07804e100b3e2855dfe5e1cca7bf30c")
        self.assertEqual(len(data["fixtures"]), 86)
        for case in data["fixtures"]:
            with self.subTest(fixture=case["label"]):
                if case["accept"]:
                    self.decode(case["text"])
                else:
                    with self.assertRaises(R.VerificationError):
                        self.decode(case["text"])

    def test_all_nonrequired_typed_rows_need_complete_valid_graphs(self):
        def change(rows):
            rows[0]["type"] = "truncated pretty-printer type"
        with self.assertRaisesRegex(R.VerificationError, "expression DAG JSON"):
            AuditFormats().check_fixture("CompactSelectedAudit", fixture("CompactSelectedAudit", change))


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

    def test_indexed_identity_private_companion_cannot_be_borrowed(self):
        roots = REQUEST["expected_scope"]["sorted_plan_roots"]
        relative = R.root_stem("JainFirst.Unconditional.ContinuationIdentityFace.Selected") + ".olean.private"
        inherited = {"owned_roots": roots, "inputs_stable": True, "acceptance": "dependency-progress-only",
                     "borrowed": {self.fresh + "/" + relative: {
                         "source": self.workspace + "/.lake/build/lib/lean/" + relative, "sha256": DIGEST}}}
        with self.assertRaisesRegex(R.VerificationError, "Owned output family"):
            R.verify_borrowed(inherited, roots, self.fresh, self.workspace)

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

    def test_old_42_root_scope_cannot_drop_the_peer_constructor(self):
        request = copy.deepcopy(REQUEST)
        request["enabled"] = True
        peer = "JainFirst.Unconditional.ContinuationIdentityFace.Selected"
        request["expected_scope"]["implementation_roots"].remove(peer)
        request["expected_scope"]["sorted_plan_roots"].remove(peer)
        del request["unchanged_sources"]["git_blobs"][R.root_stem(peer) + ".lean"]
        with self.assertRaisesRegex(R.VerificationError, "Wrong exact43 contribution scope"):
            R.validate_request(request, INVENTORY_RAW)

    def test_old_69_check_scope_cannot_drop_positive_packet_head(self):
        request = copy.deepcopy(REQUEST)
        request["enabled"] = True
        request["expected_scope"]["required_checks"] = 69
        request["expected_scope"]["distinct_required_heads"] = 66
        with self.assertRaisesRegex(R.VerificationError, "Expected-head totals differ"):
            R.validate_request(request, INVENTORY_RAW)

    def test_changed_controller_is_rejected(self):
        request = copy.deepcopy(REQUEST)
        request["enabled"] = True
        request["unchanged_sources"]["git_blobs"]["tools/lean/ci.py"] = "0" * 40
        with self.assertRaisesRegex(R.VerificationError, "Controller/gate"):
            R.validate_request(request, INVENTORY_RAW)



class CheckpointIntegrity(unittest.TestCase):
    def make_archive(self, directory, corrupt_cache=False, missing_owned_log=False, unsafe_member=False):
        request = copy.deepcopy(REQUEST)
        p = request["provider_to_bind"]
        p.update(run_id=1, run_attempt=1, job_id=2, artifact_id=3,
                 artifact_name="lean-checkpoint-1", run_tag="123",
                 actual_workflow_commit="a" * 40, compiled_checkout="a" * 40,
                 producer_workspace_prefix="/home/runner/work/repo/repo",
                 producer_state_prefix="/home/runner/work/repo/repo/.lean-ci")
        compiler = request["expected_compiler"]
        identity = {"schema": R.SCHEMA, "platform": "Linux", "architecture": "x86_64",
                    "compiler_version": "synthetic fixture only", "lake_version": "synthetic fixture only",
                    "compiler_sha256": compiler["compiler_sha256"],
                    "configuration": compiler["configuration_sha256"]}
        # This isolated archive-stage fixture is not admitted as a provider request.
        compiler["abi"] = R.sha(json.dumps(identity, sort_keys=True).encode())[:32]
        prefix = "runs/123/"
        bodies = {prefix + name: b"{}" for name in
                  ("plan.json", "summary.json", "strict-results.json", "strict-inherited.json")}
        bodies.update({prefix + "logs/" + module + ".log": b""
                       for module in request["expected_scope"]["sorted_plan_roots"]})
        if missing_owned_log:
            del bodies[prefix + "logs/" + request["expected_scope"]["audits"][-1] + ".log"]
        cache_name = "cache/" + compiler["abi"] + "/artifact.bin"
        if unsafe_member:
            cache_name = "cache/" + compiler["abi"] + "/../escape.bin"
        bodies[cache_name] = b"every unselected cache byte must be checked"
        member_hashes = {name: R.sha(raw) for name, raw in bodies.items()}
        if corrupt_cache:
            bodies[cache_name] = b"corrupted otherwise-unselected cache bytes"
        producer = {"GITHUB_REPOSITORY": R.REPO, "GITHUB_RUN_ID": "1",
                    "GITHUB_RUN_ATTEMPT": "1", "GITHUB_EVENT_NAME": "push",
                    "GITHUB_SHA": "a" * 40, "GITHUB_WORKFLOW_SHA": "a" * 40}
        marker = {"schema": R.SCHEMA, "source_commit": "a" * 40,
                  "acceptance": "cache-and-progress-only", "producer": producer,
                  "identity": identity, "files_sha256": member_hashes}
        p["checkpoint_file_count"] = len(bodies)
        buffer = io.BytesIO()
        with R.tarfile.open(fileobj=buffer, mode="w:gz") as archive:
            for name, raw in [("checkpoint.json", R.encoded(marker)), *bodies.items()]:
                entry = R.tarfile.TarInfo(name)
                entry.size = len(raw)
                archive.addfile(entry, io.BytesIO(raw))
        tar_bytes = buffer.getvalue()
        p["checkpoint_tar_sha256"] = R.sha(tar_bytes)
        p["checkpoint_tar_bytes"] = len(tar_bytes)
        archive_path = Path(directory) / "provider.zip"
        with R.zipfile.ZipFile(archive_path, "w") as archive:
            archive.writestr("checkpoint.tar.gz", tar_bytes)
            archive.writestr("checkpoint.sha256", p["checkpoint_tar_sha256"] + "  checkpoint.tar.gz\n")
        return request, archive_path, len(bodies)

    def test_complete_archive_stage_hashes_all_regular_members(self):
        with tempfile.TemporaryDirectory() as directory:
            request, archive, count = self.make_archive(directory)
            store = R.EvidenceStore(Path(directory) / "evidence", 8 * 1024**2)
            result = R.inspect_checkpoint(archive, request, store)
            self.assertEqual(result["verified_file_count"], count)
            self.assertEqual(count, 48)
            self.assertFalse(any(name.startswith("cache/") for name in store.files))
            self.assertEqual(len([name for name in store.files if name.startswith("progress/logs/")]), 43)

    def test_corrupted_unselected_cache_member_is_rejected(self):
        with tempfile.TemporaryDirectory() as directory:
            request, archive, _ = self.make_archive(directory, corrupt_cache=True)
            store = R.EvidenceStore(Path(directory) / "evidence", 8 * 1024**2)
            with self.assertRaisesRegex(R.VerificationError, "member byte hash differs"):
                R.inspect_checkpoint(archive, request, store)

    def test_missing_owned_log_is_not_a_complete_packet(self):
        with tempfile.TemporaryDirectory() as directory:
            request, archive, _ = self.make_archive(directory, missing_owned_log=True)
            store = R.EvidenceStore(Path(directory) / "evidence", 8 * 1024**2)
            with self.assertRaisesRegex(R.VerificationError, "Missing complete fresh receipts"):
                R.inspect_checkpoint(archive, request, store)

    def test_unsafe_checkpoint_path_is_rejected_without_extraction(self):
        with tempfile.TemporaryDirectory() as directory:
            request, archive, _ = self.make_archive(directory, unsafe_member=True)
            store = R.EvidenceStore(Path(directory) / "evidence", 8 * 1024**2)
            with self.assertRaisesRegex(R.VerificationError, "Unsafe or noncanonical"):
                R.inspect_checkpoint(archive, request, store)
            self.assertFalse((Path(directory) / "escape.bin").exists())



class ProviderRestoreBinding(unittest.TestCase):
    def make_provider(self, restore_conclusion):
        request = copy.deepcopy(REQUEST)
        p = request["provider_to_bind"]
        p.update(run_id=1, run_attempt=1, job_id=2, artifact_id=3,
                 artifact_name="lean-checkpoint-1", artifact_bytes=10, artifact_sha256="b" * 64,
                 actual_workflow_commit="a" * 40, compiled_checkout="a" * 40)
        run = {"id": 1, "repository": {"id": R.REPO_ID, "full_name": R.REPO},
               "head_sha": "a" * 40, "head_branch": p["branch"], "event": "push",
               "workflow_id": p["workflow_id"], "path": p["workflow_path"],
               "run_attempt": 1, "status": "completed", "conclusion": "success"}
        names = ["Verify the exact proof parent and owned source blobs",
                 "Plan exactly the owned contribution",
                 "Restore authenticated failed-build dependency progress",
                 "Incremental build and scoped fresh checks", "Upload checkpoint"]
        steps = [{"name": name, "status": "completed",
                  "conclusion": restore_conclusion if name == names[2] else "success"} for name in names]
        job = {"id": 2, "run_id": 1, "run_attempt": 1, "head_sha": "a" * 40,
               "name": "lean", "status": "completed", "conclusion": "success", "steps": steps}
        artifact = {"id": 3, "name": "lean-checkpoint-1", "size_in_bytes": 10,
                    "digest": "sha256:" + "b" * 64, "expired": False,
                    "workflow_run": {"id": 1, "head_sha": "a" * 40, "repository_id": R.REPO_ID}}
        values = {
            f"/repos/{R.REPO}/actions/runs/1": run,
            f"/repos/{R.REPO}/actions/runs/1/attempts/1": run,
            f"/repos/{R.REPO}/actions/jobs/2": job,
            f"/repos/{R.REPO}/actions/artifacts/3": artifact,
            f"/repos/{R.REPO}/actions/runs/1/attempts/1/jobs?per_page=100&page=1":
                {"total_count": 1, "jobs": [job]},
        }
        api = mock.Mock()
        api.json.side_effect = lambda path: copy.deepcopy(values[path])
        return request, api

    def test_exact_successful_restore_step_is_retained(self):
        request, api = self.make_provider("success")
        with tempfile.TemporaryDirectory() as directory:
            store = R.EvidenceStore(Path(directory) / "evidence", 1024**2)
            result = R.authenticate_provider(api, request, store)
            self.assertEqual(result["id"], 3)
            self.assertTrue((store.path / "metadata/attempt-jobs.json").is_file())
            self.assertEqual(api.json.call_count, 5)

    def test_overall_success_cannot_replace_skipped_restore(self):
        request, api = self.make_provider("skipped")
        with tempfile.TemporaryDirectory() as directory:
            store = R.EvidenceStore(Path(directory) / "evidence", 1024**2)
            with self.assertRaisesRegex(R.VerificationError, "Required producer step did not pass"):
                R.authenticate_provider(api, request, store)


if __name__ == "__main__":
    unittest.main()
