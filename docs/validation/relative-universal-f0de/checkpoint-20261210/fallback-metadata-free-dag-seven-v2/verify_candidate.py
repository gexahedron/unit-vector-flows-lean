#!/usr/bin/env python3
"""Check the saved inactive source packet without Lean, mutation or network."""

from pathlib import Path
import hashlib
import json
import re


HERE = Path(__file__).resolve().parent


def digest(data):
    return hashlib.sha256(data).hexdigest()


def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def checked(relative, expected):
    data = (HERE / relative).read_bytes()
    assert digest(data) == expected, (relative, digest(data))
    return data


audit_bytes = checked("JainFirst/Unconditional/RelativeContinuationUniversal/Audit.lean",
                      "7d6fc3814510260980c8df3a2cad0ae7392578322a0a0aabdd125a007cd0a13f")
base_bytes = checked("base-streaming-seven.lean",
                     "53b7a65e2c204778993f4db1cde0d6a30547d60e28a9f1968fd4febe8ef609e1")
helper_v1_bytes = checked("helper-v1.lean.inc",
                          "0cd76fa06ec996797f17897aad510e0b9d77d62851482f12303521c87a28bff9")
helper_v2_bytes = checked("helper-v2.lean.inc",
                          "d88e4a125fcd6d5c55e4cee6da3c87431913e6704b7ebb350b43d632b7991519")
consumer_bytes = checked("JainFirst/Unconditional/RelativeContinuationUniversal/RetainedCoefficients.lean",
                         "0bffdf3f8aea59e1616c1e6372b7524907770703170f7f32c70a89e5db2500bd")
manifest_bytes = checked("ci/lean/contributions/relative-universal-onto-20261210-f0de.json",
                         "f832f1631dddf8d43b5b554d12e7ee15e64e4f21e4cd2f17f53ec9bec8cb1d8c")
assert git_blob(audit_bytes) == "23470bf435d8e5c5f7d4b471be944b424f11a7d8"
assert git_blob(consumer_bytes) == "473fece08828054bf481113269f8be430926f555"
assert git_blob(manifest_bytes) == "dd77562224b44f02d2f12ea8f7b491b273c0a2fb"
audit = audit_bytes.decode()
base = base_bytes.decode()
helper_v1 = helper_v1_bytes.decode()
helper_v2 = helper_v2_bytes.decode()


def invert(value, path, expected_count):
    operations = json.loads((HERE / path).read_text())
    assert len(operations) == expected_count
    for operation in reversed(operations):
        assert value.count(operation["new"]) == 1, operation["description"]
        value = value.replace(operation["new"], operation["old"], 1)
    return value


assert invert(audit, "inverse-operations.json", 10) == base
assert invert(helper_v2, "helper-v1-to-v2-operations.json", 7) == helper_v1
start = audit.index("open Lean Elab Command\n")
end = audit.index("-- This preceding command", start)
assert audit[start:end] == helper_v2
assert len(helper_v1_bytes) == 26910 and len(helper_v2_bytes) == 27327

scope_base = base[base.index("  let scopes :"):base.index("  unless scopes.size")]
scope_audit = audit[audit.index("  let scopes :"):audit.index("  unless scopes.size")]
assert scope_audit == scope_base
original_checks = re.findall(r'^[ \t]*(?:throwError .*|.*collectAxioms name.*)$',
                             base[base.index("-- This preceding command"):], re.M)
assert len(original_checks) == 33
assert all(line in audit for line in original_checks)
assert 'unless scopes.size == 7 do' in audit
assert 'unless checkedPublic.size == 24 do' in audit
assert 'unless supplementalTypes.size == 1 && definitionBodies.size == 1 do' in audit
assert 'unless checkedSupplementalTypes.size == 1 && checkedDefinitionBodies.size == 1 do' in audit
assert audit.count('serializedPayloads := serializedPayloads + 1') == 3
assert audit.count('relativeUniversalDagPayload serializedPayloads .') == 3
for role, argument in [('requiredType', 'info.type'), ('supplementalType', 'info.type'),
                       ('definitionBody', 'body')]:
    assert re.search(r'relativeUniversalDagPayload serializedPayloads \.' + role +
                     r'\s+owner name info\.levelParams ' + re.escape(argument), audit)
assert 'serializedPayloads == 26 do' in audit
assert 'relativeUniversalDagDecodeRoot payload role s.decoded parsed' in helper_v2
assert '("role", .str (relativeUniversalDagRoleTag role))' in helper_v2
assert '(← (← row.getObjVal? "role").getStr?) == relativeUniversalDagRoleTag role' in helper_v2
assert 'unless Expr.equal decoded.expr original do' in helper_v2
assert 'ExprStructMap Nat' in helper_v2 and 'ExprStructMap Unit' in helper_v2
assert '| .mdata _ _ => throwError "DAG encoder refuses metadata, including an empty map"' in helper_v2
assert 'DAG metadata is forbidden, including empty metadata' in helper_v2
assert 'set_option stderrAsMessages false' in audit
assert audit.count('run_cmd do') == 1
assert 'relativeUniversalAuditEraseIndent' not in audit
assert 'repr info.type' not in audit and 'repr body' not in audit
assert not re.search(r'\b(?:sorry|admit)\b', audit)

inventory = json.loads((HERE / "role-inventory.json").read_text())
assert len(inventory['owners']) == 7
assert len(inventory['required_types']) == 24
assert len({r['name'] for r in inventory['required_types']}) == 24
assert len(inventory['supplemental_types']) == 1
assert len(inventory['definition_bodies']) == 1
assert inventory['supplemental_types'][0]['payload'] == '24'
assert inventory['definition_bodies'][0]['payload'] == '25'
assert inventory['expected_counts']['completed_payloads'] == 26
schema = json.loads((HERE / "schema.json").read_text())
assert schema['schema'] == 'relative-universal-kernel-expr-dag-metadata-free-v2'
assert schema['root_record']['role'] == ['required_type', 'supplemental_type', 'definition_body']
assert schema['audit_integration']['required_heads'] == inventory['required_types']
assert schema['audit_integration']['supplemental_types'] == inventory['supplemental_types']
assert schema['audit_integration']['definition_bodies'] == inventory['definition_bodies']

print(json.dumps({
    'status': 'source-only checks passed; no Lean execution',
    'proof_acceptance': False,
    'candidate_sha256': digest(audit_bytes),
    'candidate_git_blob_sha': git_blob(audit_bytes),
    'candidate_bytes': len(audit_bytes),
    'inverse_to_streaming_seven_exact': True,
    'helper_inverse_to_frozen_v1_exact': True,
    'helper_extraction_exact': True,
    'scope_inventory_exact': True,
    'original_guard_and_axiom_lines_preserved': len(original_checks),
    'owners': 7,
    'required_types': 24,
    'supplemental_types': 1,
    'definition_bodies': 1,
    'completed_payloads_required': 26,
    'typed_role_bound_to_independent_decoder': True,
    'consumer_sha256': digest(consumer_bytes),
    'manifest_sha256': digest(manifest_bytes),
    'no_active_source_or_ref_changes': True,
}, indent=2))
