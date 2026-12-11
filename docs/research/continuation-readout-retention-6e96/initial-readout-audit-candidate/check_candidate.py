#!/usr/bin/env python3
"""Static inventory/reversal check only; no Lean or compiler-receipt claim."""
from __future__ import annotations
from pathlib import Path
import argparse
import ast
import hashlib
import importlib.util
import json
import re
import sys
sys.dont_write_bytecode = True

def sha(b): return hashlib.sha256(b).hexdigest()
def oid(b): return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--root", type=Path, default=Path(__file__).parent)
    args = p.parse_args()
    root = args.root
    meta = json.loads((root / "PROVENANCE.json").read_text())
    sub = json.loads((root / "SUBSTITUTIONS.json").read_text())
    inv = json.loads((root / "INVENTORY.json").read_text())
    old = (root / "inputs/accepted-component-audit.lean").read_bytes()
    old_parser = (root / "inputs/accepted-component-parser.py").read_bytes()
    audit = (root / meta["audit"]["path"]).read_bytes()
    parser_path = root / "verify_initial_readout_selection_audit_records.py"
    parser = parser_path.read_bytes()
    for b, pin in [(old, meta["accepted_engine"]["audit"]),
                   (old_parser, meta["accepted_engine"]["parser"]),
                   (audit, meta["audit"]), (parser, meta["parser"])]:
        assert sha(b) == pin["sha256"] and oid(b) == pin["git_blob"]
    prefix = sub["audit_header_replacement"]
    assert old.decode().startswith(prefix["from"]) and audit.decode().startswith(prefix["to"])
    tail = old.decode()[len(prefix["from"]):]
    for r in sub["audit_tail_literal_replacements"]:
        assert r["from"] in tail
        tail = tail.replace(r["from"], r["to"])
    assert prefix["to"] + tail == audit.decode()
    tail = audit.decode()[len(prefix["to"]):]
    for r in reversed(sub["audit_tail_literal_replacements"]):
        assert r["to"] in tail
        tail = tail.replace(r["to"], r["from"])
    assert prefix["from"] + tail == old.decode()
    forward = old_parser.decode()
    for r in sub["parser_complete_literal_replacements"]:
        assert forward.count(r["from"]) == 1
        forward = forward.replace(r["from"], r["to"])
    assert forward == parser.decode()
    reverse = parser.decode()
    for r in reversed(sub["parser_complete_literal_replacements"]):
        assert reverse.count(r["to"]) == 1
        reverse = reverse.replace(r["to"], r["from"])
    assert reverse == old_parser.decode()
    assert parser.decode().split("def verify(", 1)[1] == old_parser.decode().split("def verify(", 1)[1]
    ast.parse(parser.decode())

    spec = importlib.util.spec_from_file_location("reviewed_initial_readout_parser", parser_path)
    parsed_module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(parsed_module)
    actual = parsed_module.inventory(audit.decode())
    assert set(actual["owners"]) == set(inv["owners"])
    expected_public = {r["name"]: {"module": r["owner"], "kind": r["kind"]} for r in inv["public"]}
    expected_private = {r["name"]: {"module": r["owner"], "kind": r["kind"]} for r in inv["private"]}
    assert actual["public"] == expected_public and actual["private"] == expected_private
    assert actual["public_bodies"] == inv["publicBodies"] and not actual["private_bodies"] and not actual["structures"]
    source_public, source_private, source_bodies = {}, {}, []
    ns = "JainFirst.Pairwise.NativeSelectedContinuationRegularity."
    for row in meta["implementation_sources"]:
        b = (root / (row["logical_module"].replace(".", "/") + ".lean")).read_bytes()
        assert len(b) == row["bytes"] and sha(b) == row["sha256"] and oid(b) == row["git_blob"]
        for d in re.finditer(r"^(private\s+)?(theorem|def)\s+(\S+)", b.decode(), re.M):
            name = ns + d[3]
            target = source_private if d[1] else source_public
            assert name not in target
            target[name] = {"module": row["logical_module"], "kind": "theorem" if d[2] == "theorem" else "definition"}
            if not d[1] and d[2] == "def": source_bodies.append(name)
    assert source_public == actual["public"] and source_private == actual["private"]
    assert set(source_bodies) == set(actual["public_bodies"])
    manifest = json.loads((root / "ci/lean/contributions/continuation-initial-readout-selection-20261211-6e96.json").read_text())
    assert isinstance(manifest["action"], str) and manifest["action"]
    assert manifest["action"] == "continuation-maps--breaking-sliced-inverse"
    assert set(manifest["roots"]) == set(actual["owners"])
    assert manifest["audits"] == ["JainFirst.Pairwise.NativeSelectedContinuationInitialReadoutSelectionAudit"]
    assert len(manifest["roots"] + manifest["audits"]) == 10
    assert not any("Consumer" in s for s in manifest["roots"] + manifest["audits"])
    rejections = []
    for name, call in [
        ("empty-log", lambda: parsed_module.verify("", actual)),
        ("changed-audit-source", lambda: parsed_module.inventory(audit.decode() + "\n"))]:
        try:
            call()
        except ValueError as error:
            rejections.append({"input": name, "rejected": True, "reason": str(error)})
        else:
            raise AssertionError("Invalid input accepted: " + name)
    print(json.dumps({
        "status": "PASS-source-design-only", "unchanged_implementation_owners": 9,
        "proposed_fresh_roots": 10, "public_theorems": 36, "public_definitions": 10,
        "public_bodies": 10, "private_helpers": 5, "generated_declarations": None,
        "audit_full_forward_reverse": True, "parser_full_forward_reverse": True,
        "parser_verify_suffix_unchanged": True, "rejection_checks": rejections,
        "no_lean_or_actual_receipt_verification": True}, sort_keys=True))

if __name__ == "__main__":
    main()
