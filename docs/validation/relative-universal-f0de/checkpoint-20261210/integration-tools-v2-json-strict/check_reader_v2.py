#!/usr/bin/env python3
"""Synthetic parser/state tests only. These are not compiler or proof evidence."""
from pathlib import Path
from collections import Counter
import contextlib
import copy
import hashlib
import io
import json
import runpy
import sys
import tempfile

HERE = Path(__file__).resolve().parent
reader_path = HERE / "read_dag_evidence_v2.py"
audit_path = HERE.parent / "fallback-metadata-free-dag-seven-v2/JainFirst/Unconditional/RelativeContinuationUniversal/Audit.lean"
audit_bytes = audit_path.read_bytes()
reader_bytes = reader_path.read_bytes()
assert hashlib.sha256(reader_bytes).hexdigest() == "336c7a6d505717e973311d6873b60e5474aeb390eec0d8116b0d1f69e902d91c"
assert hashlib.sha256(audit_bytes).hexdigest() == "7d6fc3814510260980c8df3a2cad0ae7392578322a0a0aabdd125a007cd0a13f"
reader = runpy.run_path(str(reader_path), run_name="reader_v2_synthetic_check")
owners, expected, supplemental, bodies = reader["source_inventory"](audit_bytes.decode())
schema = reader["SCHEMA"]
records = []
payload_number = 0


def emit(tag, row):
    records.append((tag, row))


def phase(label, owner=None, name=None):
    row = {"phase": label}
    if owner is not None:
        row.update(module=owner, name=name)
    emit("PHASE", row)


def payload(owner, name, role):
    global payload_number
    number = payload_number
    phase("metadata_free_check", owner, name)
    phase("dag_encoding", owner, name)
    table_sizes = {k: 0 for k in ("string", "name", "level", "expr")}

    def node(table, value):
        index = table_sizes[table]
        emit("DAG_NODE", {"schema": schema, "payload": str(number), "table": table,
                          "id": str(index), "value": value})
        table_sizes[table] += 1
        return str(index)

    names = {(): node("name", {"tag": "anonymous"})}
    strings = {}

    def name_id(text):
        components = tuple(text.split("."))
        for size in range(1, len(components) + 1):
            prefix = components[:size]
            if prefix not in names:
                part = prefix[-1]
                if part not in strings:
                    strings[part] = node("string", part)
                names[prefix] = node("name", {"tag": "str", "parent": names[prefix[:-1]],
                                              "string": strings[part]})
        return names[components]

    owner_id, declaration_id, universe_id = name_id(owner), name_id(name), name_id("u")
    universe_v_id = name_id("v")
    level_id = node("level", {"tag": "zero"})
    expr_id = node("expr", {"tag": "sort", "level": level_id})
    root = {"schema": schema, "payload": str(number), "role": role, "owner": owner_id,
            "declaration": declaration_id, "level_params": [universe_id, universe_v_id], "root": expr_id,
            "counts": {k: str(v) for k, v in table_sizes.items()}, "metadata_free": True,
            "roundtrip": "Expr.equal"}
    phase("dag_roundtrip", owner, name)
    emit("DAG_ROOT", root)
    payload_number += 1
    return copy.deepcopy(root)


phase("inventory")
phase("inventory_complete")
rows = []
for owner_index, owner in enumerate(owners):
    entries = [(name, kind, True, False) for name, (own, kind) in expected.items() if own == owner]
    entries.extend((name, kind, False, False) for name, (own, kind) in supplemental.items() if own == owner)
    entries.append((f"_private.synthetic.{owner_index}.generated", "definition", False, True))
    for name, kind, required, private in entries:
        phase("axioms", owner, name)
        if required:
            phase("kernel_type", owner, name)
            root = payload(owner, name, "required_type")
        else:
            root = None
        row = {"name": name, "module": owner, "private": private, "required_public": required,
               "kind": kind, "required_type": root, "axioms": ["propext"] if private else []}
        rows.append(row)
        emit("AXIOMS", row)
    own = [r for r in rows if r["module"] == owner]
    emit("ORIGIN", {"module": owner, "declarations": len(own), "private": sum(r["private"] for r in own),
                    "required_public": sum(r["required_public"] for r in own)})

for role, tag, field, inventory in [
    ("supplemental_type", "SUPPLEMENTAL_TYPE", "type", supplemental),
    ("definition_body", "DEFINITION_BODY", "body", bodies),
]:
    for name, (owner, kind) in inventory.items():
        phase(role, owner, name)
        root = payload(owner, name, role)
        emit(tag, {"name": name, "module": owner, "kind": kind, "private": False, "exported": True,
                   "required_public": role == "definition_body", "level_parameters": ["u", "v"], field: root})

emit("SUMMARY", {"expression_schema": schema, "serialized_required_types": 24,
                 "serialized_supplemental_types": 1, "serialized_definition_bodies": 1,
                 "serialized_payloads": 26, "origins": 7, "declarations": len(rows),
                 "private": sum(r["private"] for r in rows), "required_public": 24,
                 "supplemental_types": 1, "definition_bodies": 1, "distinct_axioms": ["propext"]})
assert payload_number == 26


def encoded(records):
    return b"".join(reader["PREFIX"] + tag.encode() + b" " +
                    json.dumps(row, ensure_ascii=False, separators=(",", ":")).encode() + b"\n"
                    for tag, row in records)


def first(records, tag, predicate=lambda row: True):
    return next(row for current_tag, row in records if current_tag == tag and predicate(row))


def run_case(name, records, rejection=None, source_bytes=audit_bytes):
    raw = encoded(records)
    with tempfile.TemporaryDirectory(prefix="reader-v2-synthetic-", dir=HERE) as temp:
        root = Path(temp)
        log = root / "synthetic.log"
        source = root / "Audit.lean"
        output = root / "reconstruction"
        log.write_bytes(raw)
        source.write_bytes(source_bytes)
        previous = sys.argv
        sys.argv = [str(reader_path), "--log", str(log), "--audit-source", str(source),
                    "--audit-sha256", hashlib.sha256(source_bytes).hexdigest(),
                    "--log-sha256", hashlib.sha256(raw).hexdigest(), "--output", str(output)]
        failure = None
        try:
            with contextlib.redirect_stdout(io.StringIO()):
                reader["main"]()
        except ValueError as error:
            failure = str(error)
        finally:
            sys.argv = previous
        if rejection is None:
            assert failure is None, (name, failure)
            report = json.loads((output / "readback.json").read_text())
            assert report["proof_acceptance"] is False
            assert report["payload_role_counts"] == reader["ROLE_COUNTS"]
            assert [r["payload"] for r in report["payloads"]] == list(range(26))
            assert len(list(output.glob("payload-*.json"))) == 26
            assert len(report["supplemental_types"]) == len(report["definition_bodies"]) == 1
            return {"name": name, "result": "accepted_synthetic_representation_only",
                    "raw_log_bytes": len(raw), "raw_log_sha256": hashlib.sha256(raw).hexdigest(),
                    "proof_acceptance": False}
        assert failure is not None and rejection in failure, (name, failure, rejection)
        assert not (output / "readback.json").exists(), "A failed case emitted a successful readback"
        return {"name": name, "result": "rejected", "matched_error": failure,
                "expected_error_fragment": rejection, "proof_acceptance": False}


results = [run_case("complete_synthetic_seven_origin_24_1_1", records)]


def reject(name, change, reason, source_bytes=audit_bytes):
    mutated = copy.deepcopy(records)
    change(mutated)
    results.append(run_case(name, mutated, reason, source_bytes))


reject("v1_node_schema", lambda r: first(r, "DAG_NODE").update(schema=schema[:-1] + "1"),
       "Node schema/payload/state mismatch")
reject("required_root_wrong_role", lambda r: first(r, "DAG_ROOT").update(role="supplemental_type"),
       "Wrong root role or roundtrip gate")
reject("constructor_root_wrong_role", lambda r: first(r, "DAG_ROOT", lambda x: x["payload"] == "24").update(role="required_type"),
       "Wrong root role or roundtrip gate")
reject("body_root_wrong_role", lambda r: first(r, "DAG_ROOT", lambda x: x["payload"] == "25").update(role="supplemental_type"),
       "Wrong root role or roundtrip gate")


def wrong_tag(records):
    index = next(i for i, (tag, _) in enumerate(records) if tag == "SUPPLEMENTAL_TYPE")
    records[index] = ("DEFINITION_BODY", records[index][1])


reject("constructor_record_wrong_tag", wrong_tag, "Supplemental binding outside its completed role phase")


def wrong_body_field(records):
    row = first(records, "DEFINITION_BODY")
    row["type"] = row.pop("body")


reject("body_record_wrong_field", wrong_body_field, "Unexpected fields")
reject("constructor_phase_wrong_name", lambda r: first(r, "PHASE", lambda x: x["phase"] == "supplemental_type").update(name="wrong"),
       "Constructor-type phase is out of order or has the wrong identity")
reject("duplicate_payload_id", lambda r: first(r, "DAG_NODE", lambda x: x["payload"] == "24").update(payload="23"),
       "Node schema/payload/state mismatch")


def missing_body(records):
    start = next(i for i, (tag, row) in enumerate(records)
                 if tag == "PHASE" and row["phase"] == "definition_body")
    del records[start:-1]


reject("missing_definition_body", missing_body, "Incomplete global seven-origin/24+1+1 inventory")
reject("wrong_total_count", lambda r: first(r, "SUMMARY").update(serialized_payloads=25),
       "Global summary role/origin counts mismatch")
reject("wrong_constructor_count", lambda r: first(r, "SUMMARY").update(serialized_supplemental_types=2),
       "Global summary role/origin counts mismatch")
reject("definition_before_constructor", lambda r: first(r, "PHASE", lambda x: x["phase"] == "supplemental_type").update(phase="definition_body"),
       "Definition-body phase is out of order or has the wrong identity")
reject("constructor_universe_order", lambda r: first(r, "SUPPLEMENTAL_TYPE").update(level_parameters=["v", "u"]),
       "Supplemental universe parameter order/presentation mismatch")
reject("missing_exported_flag", lambda r: first(r, "SUPPLEMENTAL_TYPE").pop("exported"),
       "Unexpected fields")
reject("unknown_phase", lambda r: first(r, "PHASE", lambda x: x["phase"] == "dag_encoding").update(phase="unknown"),
       "Unknown phase name")
mk_name = next(iter(supplemental))
reject("constructor_prior_kind_mismatch", lambda r: first(r, "AXIOMS", lambda x: x["name"] == mk_name).update(kind="definition"),
       "Supplemental payload lacks its matching exhaustive AXIOMS record")
reject("forbidden_metadata", lambda r: first(r, "DAG_NODE", lambda x: x["table"] == "expr")["value"].update(tag="mdata"),
       "Metadata is forbidden")
reject("phase_declaration_mismatch", lambda r: first(r, "PHASE", lambda x: x["phase"] == "dag_encoding").update(name="wrong"),
       "Phase refers to a different declaration")
reject("output_after_terminal_summary", lambda r: r.append(copy.deepcopy(r[-1])),
       "Output after terminal SUMMARY")
reject("incorrect_completed_table_count", lambda r: first(r, "DAG_ROOT")["counts"].update(expr="2"),
       "Wrong expr table count")
changed_source = audit_bytes.replace(
    b'RetainedMovingCoefficientPacket.sectionMap, "definition"',
    b'RetainedMovingCoefficientPacket.sectionMap, "theorem"', 1)
assert changed_source != audit_bytes
reject("source_head_kind_changed", lambda r: None,
       "Reader is bound to the exact seven-origin/twenty-four-head source", changed_source)


def unsupported_universe_display(records):
    for tag, row in records:
        if tag == "DAG_NODE" and row["payload"] == "24" and row["table"] == "string" and row["value"] == "u":
            row["value"] = "λ"
    first(records, "SUPPLEMENTAL_TYPE")["level_parameters"] = ["λ", "v"]


reject("unsupported_universe_display_fails_closed", unsupported_universe_display,
       "Declaration Name needs an explicit structural comparison")

# Regressions for the exact typed JSON equality inherited from parent 0714898f.
for role, tag, field in [("required_type", "AXIOMS", "required_type"),
                         ("supplemental_type", "SUPPLEMENTAL_TYPE", "type"),
                         ("definition_body", "DEFINITION_BODY", "body")]:
    error = ("Type payload is not bound to this AXIOMS record" if tag == "AXIOMS"
             else "Supplemental payload is not bound to its exact output field")
    for label, value in [("integer", 1), ("float", 1.0)]:
        reject(role + "_boolean_echo_as_" + label,
               lambda r, tag=tag, field=field, value=value:
                   first(r, tag, lambda x: x.get(field) is not None)[field].update(metadata_free=value),
               error)
    reject(role + "_natural_string_echo_as_integer",
           lambda r, tag=tag, field=field:
               first(r, tag, lambda x: x.get(field) is not None)[field].update(payload=0), error)
    reject(role + "_ordered_parameter_echo_reversed",
           lambda r, tag=tag, field=field:
               first(r, tag, lambda x: x.get(field) is not None)[field]["level_params"].reverse(), error)

report = {"schema": "relative-universal-reader-v2-synthetic-checks-json-strict-v1",
          "proof_acceptance": False, "compiler_acceptance": False, "actual_audit_evidence": False,
          "reader_sha256": hashlib.sha256(reader_bytes).hexdigest(),
          "audit_source_sha256": hashlib.sha256(audit_bytes).hexdigest(),
          "successful_synthetic_fixtures": 1, "rejected_synthetic_fixtures": len(results) - 1,
          "cases": results,
          "limitation": "Invented minimal Sort expressions test parser/state accounting only; they are not the actual kernel types or body. Every rejection matches its expected ValueError; other exceptions fail the check."}
print(json.dumps(report, ensure_ascii=False, indent=2))
