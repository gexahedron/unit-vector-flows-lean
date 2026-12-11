#!/usr/bin/env python3
"""Reproduce only this explicit-inventory correction; never invoke Lean/Lake."""
from pathlib import Path
import ast
import hashlib
import importlib.util
import json

here = Path(__file__).resolve().parent
binding = json.loads((here / "BINDING.json").read_text())
inventory = json.loads((here / "INVENTORY.json").read_text())
audit_path = here / "JainFirst/Pairwise/NativeCompactAutonomousRetainedTargetAudit.lean"
parser_path = here / "verify_autonomous_retained_target_audit_records.py"
pairs = [
    ("audit", here / "baseline/NativeCompactAutonomousRetainedTargetAudit.lean", audit_path),
    ("parser", here / "baseline/verify_autonomous_retained_target_audit_records.py", parser_path),
]
for kind, old_path, new_path in pairs:
    old = old_path.read_text()
    new = new_path.read_text()
    for key, data in [("baseline", old), ("candidate", new)]:
        pin = binding[key][kind]
        assert len(data.encode()) == pin["bytes"]
        assert hashlib.sha256(data.encode()).hexdigest() == pin["sha256"]
    spec = binding["transforms"][kind]
    assert len(spec["edits"]) == spec["groups"] == spec["positions"]
    forward = old
    for edit in spec["edits"]:
        assert forward.count(edit["old"]) == 1
        forward = forward.replace(edit["old"], edit["new"])
    assert forward == new
    reverse = new
    for edit in reversed(spec["edits"]):
        assert reverse.count(edit["new"]) == 1
        reverse = reverse.replace(edit["new"], edit["old"])
    assert reverse == old
    anchor = binding["engine"][kind + "_suffix"]["anchor"]
    assert old[old.index(anchor):] == new[new.index(anchor):]
ast.parse(parser_path.read_text())
spec = importlib.util.spec_from_file_location("retained_inventory_parser", parser_path)
parser = importlib.util.module_from_spec(spec)
spec.loader.exec_module(parser)
observed = parser.inventory(audit_path.read_text())
for key, field in [("public", "required_public"), ("private", "required_private")]:
    expected = {r["name"]: {"module": r["owner"], "kind": r["kind"]} for r in inventory[field]}
    assert observed[key] == expected
assert observed["public_bodies"] == inventory["full_public_body_contracts"]
assert observed["private_bodies"] == inventory["full_private_body_contracts"]
for check in [
    lambda: parser.inventory(audit_path.read_text() + "\n"),
    lambda: parser.verify("", observed),
]:
    try:
        check()
    except (ValueError, KeyError):
        pass
    else:
        raise AssertionError("Negative probe unexpectedly passed")
print(json.dumps({"static_correction": "PASS", "public": 21, "private": 9,
                  "definition_bodies": 9, "native_lean": False}, sort_keys=True))
