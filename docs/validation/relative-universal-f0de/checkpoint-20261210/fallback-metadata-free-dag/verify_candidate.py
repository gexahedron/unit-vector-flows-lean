#!/usr/bin/env python3
"""Read-only source reconstruction checks for the inactive DAG candidate; no Lean."""
from pathlib import Path
import hashlib
import json
import re

root = Path(__file__).resolve().parent
base_bytes = (root / "base-Audit.lean").read_bytes()
candidate_bytes = (root / "Audit.lean").read_bytes()
base = base_bytes.decode("utf-8")
candidate = candidate_bytes.decode("utf-8")
operations = json.loads((root / "inverse-operations.json").read_text())
proof = json.loads((root / "source-proof.json").read_text())
schema = json.loads((root / "schema.json").read_text())

def digest(data):
    return hashlib.sha256(data).hexdigest()

assert digest(base_bytes) == proof["base_audit_sha256"]
assert digest(candidate_bytes) == proof["candidate_sha256"]
assert len(candidate_bytes) == proof["candidate_bytes"]
git_sha = hashlib.sha1(b"blob " + str(len(candidate_bytes)).encode() + b"\0" + candidate_bytes).hexdigest()
assert git_sha == proof["candidate_git_blob_sha"]
assert schema["source"]["candidate_sha256"] == digest(candidate_bytes)
assert schema["source"]["candidate_git_blob_sha"] == git_sha

forward = base
for operation in operations:
    assert operation["old"] and forward.count(operation["old"]) == 1
    forward = forward.replace(operation["old"], operation["new"], 1)
assert forward.encode("utf-8") == candidate_bytes
reverse = candidate
for operation in reversed(operations):
    assert operation["new"] and reverse.count(operation["new"]) == 1
    reverse = reverse.replace(operation["new"], operation["old"], 1)
assert reverse.encode("utf-8") == base_bytes

def region(text, start, end):
    left = text.index(start)
    return text[left:text.index(end, left)]

scope_start = "  let scopes :"
scope_end = "  unless scopes.size"
base_scope = region(base, scope_start, scope_end)
candidate_scope = region(candidate, scope_start, scope_end)
assert base_scope == candidate_scope
quote = chr(96)
owners = re.findall(rf"^    \({quote}([^{quote}]+), #\[", base_scope, re.M)
heads = re.findall(rf'^      \({quote}([^{quote}]+), "([^"]+)"\)', base_scope, re.M)
assert len(owners) == 6 and len(heads) == 20
assert schema["audit_integration"]["owners"] == owners
assert schema["audit_integration"]["required_heads"] == [
    {"name": name, "kind": kind} for name, kind in heads
]
inventory_start = "  let namesByOrigin :"
inventory_end = '  relativeUniversalAuditEmit "PHASE" (Json.mkObj [("phase", toJson "inventory_complete")])'
assert region(base, inventory_start, inventory_end) == region(candidate, inventory_start, inventory_end)

preserved_checks = [
    "scopes.size == 6", "checkedPublic.size == 20", "fullEnv.constants.fold",
    "let axioms ← collectAxioms name", "unless allowed.contains axiomName do",
    "unless fullEnv.contains name && publicEnv.contains name do",
    "if isPrivateName name then", "unless names.contains name do",
    "unless kindOf info == expectedKind do", "imp.isExported", "imp.importAll",
    "if checkedOwners.contains owner then", "if checkedPublic.contains name then",
    "if names.isEmpty then", "if required.isEmpty then",
    "set_option stderrAsMessages false",
]
for check in preserved_checks:
    assert base.count(check) == candidate.count(check) == 1, check

for prohibited in [
    "consumeMData", "removeMData", "eraseMData", "mkLevelMax", "mkLevelIMax",
    "repr info.type", "Expr.eqv", "isDefEq",
]:
    assert prohibited not in candidate, prohibited
assert not re.search(r"\b(?:sorry|admit)\b", candidate)
assert candidate.count("Json.parse serialized") == 2
assert "unless Expr.equal decoded.expr original do" in candidate
assert "unless serializedRequiredTypes == checkedPublic.size do" in candidate
assert 'let some value := entries[i]?' in candidate

print(json.dumps({
    "status": "source-only mechanical checks passed; no elaboration or acceptance",
    "base_sha256": digest(base_bytes),
    "candidate_sha256": digest(candidate_bytes),
    "candidate_git_blob_sha": git_sha,
    "candidate_bytes": len(candidate_bytes),
    "inverse_operations": len(operations),
    "forward_exact": True,
    "reverse_exact": True,
    "scope_and_inventory_exact": True,
    "origins": len(owners),
    "required_heads": len(heads),
    "preserved_check_sites": len(preserved_checks),
}, indent=2, sort_keys=True))
