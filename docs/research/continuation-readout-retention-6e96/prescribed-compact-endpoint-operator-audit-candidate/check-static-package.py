#!/usr/bin/env python3
"""Reproduce this source-only audit specialization; never invokes Lean or Lake."""
from pathlib import Path
import ast
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent

def require(condition, message):
    if not condition:
        raise ValueError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def positions(text, needle):
    result = []
    start = 0
    while True:
        at = text.find(needle, start)
        if at < 0:
            return result
        result.append(at)
        start = at + len(needle)

def replace_at(text, offsets, old, new):
    for at in reversed(offsets):
        require(text[at:at + len(old)] == old, "Transformation literal mismatch")
        text = text[:at] + new + text[at + len(old):]
    return text

def check_derivation(section):
    original = (HERE / section["baseline_file"]).read_text()
    candidate = (HERE / section["candidate_file"]).read_text()
    require(digest(original.encode()) == section["baseline_sha256"], "Wrong baseline")
    require(digest(candidate.encode()) == section["candidate_sha256"], "Wrong candidate")
    current = original
    for group in section["groups"]:
        before = positions(current, group["from"])
        require(before == group["positions"] and len(before) == group["count"],
                "Before positions or count differ")
        after = [at + i * (len(group["to"]) - len(group["from"]))
                 for i, at in enumerate(before)]
        require(after == group["after_positions"], "After positions differ")
        current = replace_at(current, before, group["from"], group["to"])
    require(current == candidate, "Whole forward differs")
    for group in reversed(section["groups"]):
        current = replace_at(current, group["after_positions"], group["to"], group["from"])
    require(current == original, "Whole reverse differs")
    return original, candidate

def main():
    binding = json.loads((HERE / "BINDING.json").read_text())
    old_audit, audit = check_derivation(binding["audit"])
    old_parser, parser = check_derivation(binding["parser"])
    normalized = audit
    for group in reversed(binding["audit"]["groups"][8:]):
        normalized = replace_at(normalized, group["after_positions"], group["to"], group["from"])
    require(normalized[normalized.index("  let kindOf"):] ==
            old_audit[old_audit.index("  let kindOf"):], "Audit engine differs")
    require(parser[parser.index("def verify("):] ==
            old_parser[old_parser.index("def verify("):], "Parser engine differs")
    ast.parse(parser)
    source = (HERE / binding["source"]["logical_path"]).read_bytes()
    require(digest(source) == binding["source"]["sha256"], "Implementation source differs")
    inventory = json.loads((HERE / "INVENTORY.json").read_text())
    rows = inventory["contracts"]
    public = [r for r in rows if not r["private"]]
    private = [r for r in rows if r["private"]]
    require(len(rows) == 9 and len(public) == 3 and len(private) == 6, "Named census differs")
    require(sum(r["kind"] == "definition" for r in rows) == 4, "Body census differs")
    require(len(inventory["proof_local_bindings"]) == 12, "Proof-local census differs")
    manifest = json.loads((HERE / binding["manifest_file"]).read_text())
    require(manifest["roots"] == [inventory["owner"]] and
            manifest["audits"] == ["JainFirst.Pairwise.NativeSelectedCompactPrescribedEndpointOperatorAudit"] and
            manifest["action"] == "continuation-maps--breaking-sliced-inverse", "Manifest differs")
    print(json.dumps({"status": "PASS", "scope": "source-only static specialization",
        "public_contracts": 3, "private_contracts": 6, "definition_bodies": 4,
        "implementation_roots": 1, "audit_roots": 1,
        "compiler_or_receipt_acceptance": False}, indent=2))

if __name__ == "__main__":
    main()
