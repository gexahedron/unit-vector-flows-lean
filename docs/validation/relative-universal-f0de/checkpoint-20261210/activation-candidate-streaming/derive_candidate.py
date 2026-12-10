#!/usr/bin/env python3
"""Derive an inactive seven-origin Audit streaming candidate; never edit active files."""
from pathlib import Path
import difflib
import hashlib
import json

HERE = Path(__file__).resolve().parent
ROOT = HERE.parents[2]
ACTIVE = ROOT / "JainFirst/Unconditional/RelativeContinuationUniversal/Audit.lean"
FROZEN = ROOT / ".lean-ci/relative-universal-f0de/activation-candidate/JainFirst/Unconditional/RelativeContinuationUniversal/Audit.lean"
OUTPUT = HERE / "JainFirst/Unconditional/RelativeContinuationUniversal/Audit.lean"
ACTIVE_SHA = "9746a546954c4337877f5d029c5c2ad803b147cde1fecf239d8d55f186663a31"
FROZEN_SHA = "78364013c4252d58ee1ebee6b1ff4db77972d42e2848c60cfae57f3f1fc58e02"

def sha(data):
    return hashlib.sha256(data).hexdigest()

def save(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        assert path.read_bytes() == data, f"Refusing to overwrite mismatching file: {path}"
    else:
        path.write_bytes(data)

active_bytes = ACTIVE.read_bytes()
frozen_bytes = FROZEN.read_bytes()
assert sha(active_bytes) == ACTIVE_SHA
assert sha(frozen_bytes) == FROZEN_SHA
active = active_bytes.decode("utf-8")
frozen = frozen_bytes.decode("utf-8")

def between(text, start, end):
    assert text.count(start) == 1
    i = text.index(start)
    j = text.index(end, i)
    return text[i:j]

helper = between(active, "/-- Flush each complete record directly", "/-- Retain every representation fragment")
option = between(active, "-- This preceding command changes", "run_cmd do")
inventory = '  relativeUniversalAuditEmit "PHASE" (Json.mkObj [("phase", toJson "inventory")])\n'
inventory_complete = '  relativeUniversalAuditEmit "PHASE" (Json.mkObj [("phase", toJson "inventory_complete")])\n'
axioms_phase = '''      relativeUniversalAuditEmit "PHASE" (Json.mkObj [
        ("phase", toJson "axioms"),
        ("module", toJson owner.toString),
        ("name", toJson name.toString)])
'''
type_phase = '''      if requiredNames.contains name then
        relativeUniversalAuditEmit "PHASE" (Json.mkObj [
          ("phase", toJson "kernel_type"),
          ("module", toJson owner.toString),
          ("name", toJson name.toString)])
'''
for fragment in [helper, option, inventory, inventory_complete, axioms_phase, type_phase]:
    assert active.count(fragment) == 1

candidate = frozen
operations = []
def replace_once(label, before, after):
    global candidate
    assert candidate.count(before) == 1, label
    candidate = candidate.replace(before, after)
    operations.append({"label": label, "before": before, "after": after})

replace_once("approved stderr emitter", "open Lean Elab Command\n\n", "open Lean Elab Command\n\n" + helper)
replace_once("approved preceding standalone output option", "run_cmd do\n", option + "run_cmd do\n")
replace_once("approved inventory start phase", "  let namesByOrigin : Std.HashMap Name (Array Name) :=\n", inventory + "  let namesByOrigin : Std.HashMap Name (Array Name) :=\n")
replace_once("approved inventory complete phase", "        else buckets\n  for imp in env.imports do\n", "        else buckets\n" + inventory_complete + "  for imp in env.imports do\n")
replace_once("approved recursive axioms phase", "      let axioms ← collectAxioms name\n", axioms_phase + "      let axioms ← collectAxioms name\n")
replace_once("approved required kernel type phase", "      let row := Json.mkObj [\n", type_phase + "      let row := Json.mkObj [\n")

supplemental_phase = '''    relativeUniversalAuditEmit "PHASE" (Json.mkObj [
      ("phase", toJson "supplemental_type"),
      ("module", toJson owner.toString),
      ("name", toJson name.toString)])
'''
definition_phase = '''    relativeUniversalAuditEmit "PHASE" (Json.mkObj [
      ("phase", toJson "definition_body"),
      ("module", toJson owner.toString),
      ("name", toJson name.toString)])
'''
anchor = '      throwError m!"Relative continuation universal supplemental type is open: {name}"\n    let row := Json.mkObj [\n'
replace_once("supplemental constructor type phase", anchor, anchor.replace("    let row", supplemental_phase + "    let row"))
anchor = '      throwError m!"Relative continuation universal definition body is open: {name}"\n    let row := Json.mkObj [\n'
replace_once("literal definition body phase", anchor, anchor.replace("    let row", definition_phase + "    let row"))
for tag, variable, spaces in [
    ("AXIOMS", "row", 6),
    ("ORIGIN", "originSummary", 4),
    ("SUPPLEMENTAL_TYPE", "row", 4),
    ("DEFINITION_BODY", "row", 4),
    ("SUMMARY", "summary", 2),
]:
    prefix = " " * spaces
    before = prefix + 'logInfo m!"RELATIVE_CONTINUATION_UNIVERSAL_' + tag + ' {' + variable + '.compress}"'
    after = prefix + 'relativeUniversalAuditEmit "' + tag + '" ' + variable
    replace_once("stream complete " + tag + " payload", before, after)

normalized = candidate
for op in reversed(operations):
    assert normalized.count(op["after"]) == 1, op["label"]
    normalized = normalized.replace(op["after"], op["before"])
assert normalized.encode("utf-8") == frozen_bytes
assert between(candidate, "  let scopes :", "  let kindOf :") == between(frozen, "  let scopes :", "  let kindOf :")
assert between(candidate, "/-- Retain every representation fragment", "-- This preceding command changes") == between(frozen, "/-- Retain every representation fragment", "run_cmd do")
assert 'unless scopes.size == 7 do' in candidate
assert 'unless checkedPublic.size == 24 do' in candidate
assert candidate.count('unless supplementalTypes.size == 1 && definitionBodies.size == 1 do') == 1
assert candidate.count('unless checkedSupplementalTypes.size == 1 && checkedDefinitionBodies.size == 1 do') == 1
assert candidate.count('repr info.type') == frozen.count('repr info.type') == 2
assert candidate.count('repr body') == frozen.count('repr body') == 1
assert 'logInfo' not in candidate
assert candidate.count('set_option stderrAsMessages false') == 1
assert candidate.count('relativeUniversalAuditEmit "PHASE"') == 6
assert ACTIVE.read_bytes() == active_bytes
assert FROZEN.read_bytes() == frozen_bytes

candidate_bytes = candidate.encode("utf-8")
save(OUTPUT, candidate_bytes)
save(HERE / "approved-six-origin-Audit.lean", active_bytes)
save(HERE / "streaming-delta.patch", "".join(difflib.unified_diff(
    frozen.splitlines(keepends=True), candidate.splitlines(keepends=True),
    fromfile="frozen-seven-origin/Audit.lean",
    tofile="inactive-seven-origin-streaming/Audit.lean"
)).encode("utf-8"))
save(HERE / "inverse-operations.json", (json.dumps({
    "schema": "relative-universal.audit-streaming-transform.v1",
    "frozen_source_sha256": FROZEN_SHA,
    "approved_active_source_sha256": ACTIVE_SHA,
    "candidate_source_sha256": sha(candidate_bytes),
    "operations": operations,
}, ensure_ascii=False, indent=2) + "\n").encode("utf-8"))
report = {
    "status": "inactive; source derivation and inverse check only; no compiler acceptance",
    "frozen_source": str(FROZEN.relative_to(ROOT)),
    "frozen_source_sha256": FROZEN_SHA,
    "approved_active_source": str(ACTIVE.relative_to(ROOT)),
    "approved_active_source_sha256": ACTIVE_SHA,
    "candidate": str(OUTPUT.relative_to(ROOT)),
    "candidate_sha256": sha(candidate_bytes),
    "candidate_bytes": len(candidate_bytes),
    "exact_inverse_to_frozen_source": True,
    "approved_common_fragments_byte_identical": True,
    "scope_and_supplemental_declarations_byte_identical": True,
    "indentation_eraser_byte_identical": True,
    "preserved_origins": 7,
    "preserved_required_heads": 24,
    "preserved_mandatory_constructor_type_payloads": 1,
    "preserved_mandatory_definition_body_payloads": 1,
    "complete_payload_emit_sites": 5,
    "phase_emit_sites": 6,
    "new_supplemental_phase_labels": ["supplemental_type", "definition_body"],
    "raw_required_type_serialization_unchanged": True,
    "raw_constructor_type_serialization_unchanged": True,
    "raw_definition_body_serialization_unchanged": True,
    "all_guards_inventory_and_recursive_axiom_checks_unchanged": True,
    "active_and_frozen_inputs_unchanged_after_derivation": True,
    "lean_invocations": 0,
    "active_source_or_manifest_mutations": 0,
    "git_index_or_head_mutations": 0,
    "common_controller_mutations": 0,
    "remaining_gates": [
        "independent exact-byte source review",
        "root authorization after core Audit acceptance",
        "fresh seven-origin elaboration and complete Audit output acceptance",
    ],
}
save(HERE / "source-proof.json", (json.dumps(report, ensure_ascii=False, indent=2) + "\n").encode("utf-8"))
print(json.dumps(report, indent=2))
