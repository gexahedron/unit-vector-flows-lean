#!/usr/bin/env python3
"""Prepare an inactive exact-byte seven-origin DAG candidate; never run Lean."""

from pathlib import Path
import difflib
import hashlib
import json
import re


HERE = Path(__file__).resolve().parent
LANE = HERE.parent
SEVEN = LANE / "activation-candidate-streaming/JainFirst/Unconditional/RelativeContinuationUniversal/Audit.lean"
SIX = LANE / "fallback-metadata-free-dag/Audit.lean"
CONSUMER = LANE / "activation-candidate/JainFirst/Unconditional/RelativeContinuationUniversal/RetainedCoefficients.lean"
MANIFEST = LANE / "activation-candidate/ci/lean/contributions/relative-universal-onto-20261210-f0de.json"
AUDIT_REL = Path("JainFirst/Unconditional/RelativeContinuationUniversal/Audit.lean")
CONSUMER_REL = Path("JainFirst/Unconditional/RelativeContinuationUniversal/RetainedCoefficients.lean")
MANIFEST_REL = Path("ci/lean/contributions/relative-universal-onto-20261210-f0de.json")


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob_sha(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def checked(path, digest):
    data = path.read_bytes()
    assert sha(data) == digest, (str(path), sha(data))
    return data


def save(path, data):
    if isinstance(data, str):
        data = data.encode()
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == data, f"Refusing to overwrite nonidentical file: {path}"
    else:
        path.write_bytes(data)


def save_json(name, value):
    save(HERE / name, json.dumps(value, ensure_ascii=False, indent=2) + "\n")


def replace_once(source, operations, old, new, description):
    assert source.count(old) == 1, (description, source.count(old))
    operations.append({"old": old, "new": new, "description": description})
    return source.replace(old, new, 1)


seven_bytes = checked(SEVEN, "53b7a65e2c204778993f4db1cde0d6a30547d60e28a9f1968fd4febe8ef609e1")
six_bytes = checked(SIX, "5168729ebc21dc6e8fc8e8ce9909b48a363814b5ce200902985a341c91d7054f")
consumer_bytes = checked(CONSUMER, "0bffdf3f8aea59e1616c1e6372b7524907770703170f7f32c70a89e5db2500bd")
manifest_bytes = checked(MANIFEST, "f832f1631dddf8d43b5b554d12e7ee15e64e4f21e4cd2f17f53ec9bec8cb1d8c")
seven = seven_bytes.decode()
six = six_bytes.decode()
start = six.index("open Lean Elab Command\n")
end = six.index("-- This preceding command", start)
helper_v1 = six[start:end]
assert len(helper_v1.encode()) == 26910
assert sha(helper_v1.encode()) == "0cd76fa06ec996797f17897aad510e0b9d77d62851482f12303521c87a28bff9"

helper_ops = []
helper_v2 = helper_v1
helper_v2 = replace_once(helper_v2, helper_ops,
    '  "relative-universal-kernel-expr-dag-metadata-free-v1"',
    '  "relative-universal-kernel-expr-dag-metadata-free-v2"',
    "Give the role-extended wire protocol its own explicit schema version")
helper_v2 = replace_once(helper_v2, helper_ops,
    "private def relativeUniversalDagNat (n : Nat) : Json :=\n",
    """private inductive RelativeUniversalDagRole where
  | requiredType
  | supplementalType
  | definitionBody

private def relativeUniversalDagRoleTag : RelativeUniversalDagRole → String
  | .requiredType => "required_type"
  | .supplementalType => "supplemental_type"
  | .definitionBody => "definition_body"

private def relativeUniversalDagNat (n : Nat) : Json :=
""",
    "Introduce exactly three typed payload roles with fixed serialized tags")
helper_v2 = replace_once(helper_v2, helper_ops,
    "private def relativeUniversalDagDecodeRoot (payload : Nat)\n",
    "private def relativeUniversalDagDecodeRoot (payload : Nat) (role : RelativeUniversalDagRole)\n",
    "Require an expected role in the independent root decoder")
helper_v2 = replace_once(helper_v2, helper_ops,
    '  unless (← (← row.getObjVal? "role").getStr?) == "required_type" do\n',
    '  unless (← (← row.getObjVal? "role").getStr?) == relativeUniversalDagRoleTag role do\n',
    "Compare the actual parsed role with the caller's expected role")
helper_v2 = replace_once(helper_v2, helper_ops,
    "private def relativeUniversalDagRequiredType (payload : Nat) (owner name : Name)\n",
    "private def relativeUniversalDagPayload (payload : Nat) (role : RelativeUniversalDagRole)\n    (owner name : Name)\n",
    "Generalize the completed payload wrapper to the three explicit roles")
helper_v2 = replace_once(helper_v2, helper_ops,
    '      ("role", .str "required_type"), ("owner", relativeUniversalDagNat ownerId),\n',
    '      ("role", .str (relativeUniversalDagRoleTag role)), ("owner", relativeUniversalDagNat ownerId),\n',
    "Serialize the caller's role into the completed root descriptor")
helper_v2 = replace_once(helper_v2, helper_ops,
    "    let decoded ← match relativeUniversalDagDecodeRoot payload s.decoded parsed with\n",
    "    let decoded ← match relativeUniversalDagDecodeRoot payload role s.decoded parsed with\n",
    "Decode the actual serialized root against the same expected role")

audit_ops = []
candidate = seven
seven_start = seven.index("open Lean Elab Command\n")
seven_end = seven.index("-- This preceding command", seven_start)
candidate = replace_once(candidate, audit_ops, seven[seven_start:seven_end], helper_v2,
    "Replace only the raw representation helper block with the role-extended lossless DAG helper")
candidate = replace_once(candidate, audit_ops,
    "# Actual-origin audit for relative continuation universal surjectivity\n",
    """# Actual-origin audit for relative continuation universal surjectivity

INACTIVE SEVEN-ORIGIN V2 CANDIDATE: metadata-free, lossless expression DAGs
with distinct required-type, supplemental-type and definition-body roles.
This copy is uncompiled and does not replace the active six-origin Audit.
""",
    "Label this file as inactive seven-origin V2 source")
candidate = replace_once(candidate, audit_ops,
    "  let mut privateCount := 0\n",
    """  let mut privateCount := 0
  let mut serializedRequiredTypes := 0
  let mut serializedSupplementalTypes := 0
  let mut serializedDefinitionBodies := 0
  let mut serializedPayloads := 0
""",
    "Track successful payloads separately by role and with one shared ID counter")
candidate = replace_once(candidate, audit_ops,
    "      let row := Json.mkObj [\n",
    """      let requiredType ←
        if requiredNames.contains name then
          relativeUniversalDagPayload serializedPayloads .requiredType
            owner name info.levelParams info.type
        else pure Json.null
      if requiredNames.contains name then
        serializedRequiredTypes := serializedRequiredTypes + 1
        serializedPayloads := serializedPayloads + 1
      let row := Json.mkObj [
""",
    "Serialize each required head's exact kernel type with the required-type role")
candidate = replace_once(candidate, audit_ops,
    '        ("required_type", if requiredNames.contains name then\n          toJson ((relativeUniversalAuditEraseIndent (repr info.type)).pretty) else Json.null),',
    '        ("required_type", requiredType),',
    "Use the completed required-type descriptor in the original AXIOMS row")
candidate = replace_once(candidate, audit_ops,
    '      ("phase", toJson "supplemental_type"),\n      ("module", toJson owner.toString),\n      ("name", toJson name.toString)])\n    let row := Json.mkObj [\n',
    """      ("phase", toJson "supplemental_type"),
      ("module", toJson owner.toString),
      ("name", toJson name.toString)])
    let supplementalType ← relativeUniversalDagPayload serializedPayloads .supplementalType
      owner name info.levelParams info.type
    serializedSupplementalTypes := serializedSupplementalTypes + 1
    serializedPayloads := serializedPayloads + 1
    let row := Json.mkObj [
""",
    "Serialize the checked constructor's exact full type with the supplemental-type role")
candidate = replace_once(candidate, audit_ops,
    '      ("type", toJson ((relativeUniversalAuditEraseIndent (repr info.type)).pretty))]',
    '      ("type", supplementalType)]',
    "Use the completed constructor-type descriptor in the original supplemental row")
candidate = replace_once(candidate, audit_ops,
    '      ("phase", toJson "definition_body"),\n      ("module", toJson owner.toString),\n      ("name", toJson name.toString)])\n    let row := Json.mkObj [\n',
    """      ("phase", toJson "definition_body"),
      ("module", toJson owner.toString),
      ("name", toJson name.toString)])
    let definitionBody ← relativeUniversalDagPayload serializedPayloads .definitionBody
      owner name info.levelParams body
    serializedDefinitionBodies := serializedDefinitionBodies + 1
    serializedPayloads := serializedPayloads + 1
    let row := Json.mkObj [
""",
    "Serialize the checked definition's exact d.value with the definition-body role")
candidate = replace_once(candidate, audit_ops,
    '      ("body", toJson ((relativeUniversalAuditEraseIndent (repr body)).pretty))]',
    '      ("body", definitionBody)]',
    "Use the completed body descriptor in the original definition-body row")
candidate = replace_once(candidate, audit_ops,
    "  let summary := Json.mkObj [\n",
    """  unless serializedRequiredTypes == checkedPublic.size &&
      serializedSupplementalTypes == checkedSupplementalTypes.size &&
      serializedDefinitionBodies == checkedDefinitionBodies.size &&
      serializedPayloads == serializedRequiredTypes + serializedSupplementalTypes +
        serializedDefinitionBodies && serializedPayloads == 26 do
    throwError "Relative continuation universal role-specific DAG payload coverage is incomplete"
  let summary := Json.mkObj [
    ("expression_schema", .str relativeUniversalDagSchema),
    ("serialized_required_types", toJson serializedRequiredTypes),
    ("serialized_supplemental_types", toJson serializedSupplementalTypes),
    ("serialized_definition_bodies", toJson serializedDefinitionBodies),
    ("serialized_payloads", toJson serializedPayloads),
""",
    "Add role-specific 24+1+1 coverage and globally unique 26-payload accounting")

recovered = candidate
for op in reversed(audit_ops):
    assert recovered.count(op["new"]) == 1, op["description"]
    recovered = recovered.replace(op["new"], op["old"], 1)
assert recovered.encode() == seven_bytes
recovered_helper = helper_v2
for op in reversed(helper_ops):
    assert recovered_helper.count(op["new"]) == 1, op["description"]
    recovered_helper = recovered_helper.replace(op["new"], op["old"], 1)
assert recovered_helper == helper_v1

save(HERE / AUDIT_REL, candidate)
save(HERE / CONSUMER_REL, consumer_bytes)
save(HERE / MANIFEST_REL, manifest_bytes)
save(HERE / "base-streaming-seven.lean", seven_bytes)
save(HERE / "helper-v1.lean.inc", helper_v1)
save(HERE / "helper-v2.lean.inc", helper_v2)
save_json("inverse-operations.json", audit_ops)
save_json("helper-v1-to-v2-operations.json", helper_ops)
save(HERE / "source-delta.patch", "".join(difflib.unified_diff(
    seven.splitlines(keepends=True), candidate.splitlines(keepends=True),
    fromfile="reviewed-streaming-seven/Audit.lean", tofile="inactive-seven-dag-v2/Audit.lean")))
save(HERE / "helper-v1-to-v2.patch", "".join(difflib.unified_diff(
    helper_v1.splitlines(keepends=True), helper_v2.splitlines(keepends=True),
    fromfile="frozen-v1/helper", tofile="inactive-seven-v2/helper")))

scope_source = seven[seven.index("  let scopes :"):seven.index("  unless scopes.size")]
owner = None
required = []
owners = []
for line in scope_source.splitlines():
    match = re.search(r"^    \(`(JainFirst\.Unconditional\.[^,]+), #\[", line)
    if match:
        owner = match.group(1)
        owners.append(owner)
    match = re.search(r'^      \(`([^,]+), "([^"]+)"\)', line)
    if match:
        required.append({"owner": owner, "name": match.group(1), "kind": match.group(2),
                         "role": "required_type", "source": "ConstantInfo.type",
                         "record": "AXIOMS", "field": "required_type"})
assert len(owners) == 7 and len(set(owners)) == 7
assert len(required) == 24 and len({x["name"] for x in required}) == 24
retained_owner = "JainFirst.Unconditional.RelativeContinuationUniversal.RetainedCoefficients"
retained_prefix = "JainFirst.Pairwise.NativeRelativeContinuationUniversal.RetainedMovingCoefficientPacket"
supplemental = [{"owner": retained_owner, "name": retained_prefix + ".mk", "kind": "constructor",
                 "role": "supplemental_type", "source": "ConstantInfo.type", "record": "SUPPLEMENTAL_TYPE",
                 "field": "type", "payload": "24"}]
bodies = [{"owner": retained_owner, "name": retained_prefix + ".sectionMap", "kind": "definition",
           "role": "definition_body", "source": "DefinitionVal.value", "record": "DEFINITION_BODY",
           "field": "body", "payload": "25"}]
inventory = {"schema": "relative-universal-seven-dag-role-inventory-v2", "owners": owners,
             "required_types": required, "supplemental_types": supplemental, "definition_bodies": bodies,
             "expected_counts": {"origins": 7, "required_type": 24, "supplemental_type": 1,
                                 "definition_body": 1, "completed_payloads": 26},
             "required_payload_ids": "0 through 23; actual qsort Name.quickLt order inside each source origin",
             "unique_key": "payload ID; additionally owner + exact declaration Name + checked role",
             "scope": "All originating declarations, including private/generated declarations, still receive recursive axiom checks."}
save_json("role-inventory.json", inventory)

schema = json.loads((LANE / "fallback-metadata-free-dag/schema.json").read_text())
schema["schema"] = "relative-universal-kernel-expr-dag-metadata-free-v2"
schema["status"] = "inactive seven-origin source-only candidate; no elaboration or proof acceptance"
schema["source"] = {"base_streaming_seven_sha256": sha(seven_bytes),
                    "frozen_six_dag_v1_sha256": sha(six_bytes),
                    "candidate_sha256": sha(candidate.encode()),
                    "candidate_git_blob_sha": blob_sha(candidate.encode()),
                    "v1_helper_sha256": sha(helper_v1.encode()),
                    "v2_helper_sha256": sha(helper_v2.encode())}
schema["root_record"]["role"] = ["required_type", "supplemental_type", "definition_body"]
schema["root_record"]["role_check"] = "The independent decoder receives a typed expected role and requires the parsed serialized role string to equal its exact tag."
schema["audit_integration"] = {
    "required_type": "AXIOMS.required_type contains the completed required_type descriptor for each required head; all other declarations retain null.",
    "supplemental_type": "SUPPLEMENTAL_TYPE.type contains the constructor's completed supplemental_type descriptor for the exact ConstantInfo.type.",
    "definition_body": "DEFINITION_BODY.body contains the definition's completed definition_body descriptor for the exact DefinitionVal.value.",
    "payload_numbering": "One counter assigns IDs 0 through 25; increments occur only after completed decoding, structural roundtrip and root emission. Required types precede supplemental type and body.",
    "summary_additions": ["expression_schema", "serialized_required_types", "serialized_supplemental_types", "serialized_definition_bodies", "serialized_payloads"],
    "new_coverage_guard": "Role counters equal the original checked-head/constructor/body counts, their sum equals the global counter, and the global counter is exactly 26.",
    "original_guards": "Exactly 7 origins, exactly 24 required heads, exactly one supplemental type and one definition body, with all original visibility/ownership/kind/closedness/axiom guards.",
    "owners": owners,
    "required_heads": required,
    "supplemental_types": supplemental,
    "definition_bodies": bodies}
schema["v1_diagnostic_limit"] = "The frozen V1 codec diagnostic does not validate the V2 role extension. Exact role/schema changes require separate source review and fresh elaboration/role tests before activation."
save_json("schema.json", schema)

original_checks = re.findall(r'^[ \t]*(?:throwError .*|.*collectAxioms name.*)$', seven[seven_end:], re.M)
for line in original_checks:
    assert line in candidate, line
assert scope_source in candidate
assert "relativeUniversalAuditEraseIndent" not in candidate
assert "repr info.type" not in candidate and "repr body" not in candidate
assert candidate.count("serializedPayloads := serializedPayloads + 1") == 3
assert candidate.count("relativeUniversalDagPayload serializedPayloads .") == 3
assert candidate.count("set_option stderrAsMessages false") == 1
assert candidate.count("run_cmd do") == 1
save_json("source-proof.json", {
    "schema": "relative-universal-seven-dag-source-preservation-v2",
    "status": "mechanical source-only checks; no Lean process or proof acceptance",
    "candidate_sha256": sha(candidate.encode()), "candidate_bytes": len(candidate.encode()),
    "candidate_git_blob_sha": blob_sha(candidate.encode()), "base_streaming_seven_sha256": sha(seven_bytes),
    "frozen_six_dag_v1_sha256": sha(six_bytes), "inverse_to_streaming_seven_exact": True,
    "helper_inverse_to_frozen_v1_exact": True, "audit_operation_count": len(audit_ops),
    "helper_operation_count": len(helper_ops), "scope_inventory_byte_identical": True,
    "original_guard_and_axiom_lines_preserved": len(original_checks),
    "all_original_loop_and_guard_logic_preserved_except_expression_rendering": True,
    "v1_helper_sha256": sha(helper_v1.encode()), "v1_helper_bytes": len(helper_v1.encode()),
    "v2_helper_sha256": sha(helper_v2.encode()), "v2_helper_bytes": len(helper_v2.encode()),
    "consumer_sha256": sha(consumer_bytes), "consumer_git_blob_sha": blob_sha(consumer_bytes),
    "manifest_sha256": sha(manifest_bytes), "manifest_git_blob_sha": blob_sha(manifest_bytes),
    "wire_role_extension": "Only explicit schema version, typed role/tag, expected-role decoder parameter/check, wrapper role encoding/call differ from the frozen V1 helper.",
    "unchanged_codec": "Literal Name/Level/Expr nodes, BinderInfo/Literal/nondep fields, metadata rejection, exact emitted-string JSON decoding, Expr.equal roundtrip, and provenance comparisons.",
    "definition_source": "Original match on ConstantInfo.defnInfo; serialize d.value with no unfolding, reduction, normalization or metadata removal.",
    "roundtrip_scope": "All 24 required full kernel types, one constructor full kernel type, and one full elaborated definition body.",
    "no_active_source_or_ref_changes": True, "no_lean_run": True,
    "pending": ["Independent exact source/schema/role review", "V2 codec elaboration and role tests",
                "Complete actual 24+1+1 roundtrips", "Full seven-origin strict acceptance and complete artifact reconstruction"]})

print(json.dumps({"candidate_path": str((HERE / AUDIT_REL).resolve()), "bytes": len(candidate.encode()),
                  "sha256": sha(candidate.encode()), "git_blob_sha": blob_sha(candidate.encode()),
                  "helper_bytes": len(helper_v2.encode()), "helper_sha256": sha(helper_v2.encode()),
                  "audit_inverse_operations": len(audit_ops), "helper_inverse_operations": len(helper_ops),
                  "original_guard_and_axiom_lines_preserved": len(original_checks), "proof_acceptance": False}, indent=2))
