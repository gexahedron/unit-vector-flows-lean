#!/usr/bin/env python3
"""Static review of the frozen cylindrical audit specialization; no Lean."""
from __future__ import annotations
import argparse
import ast
from collections import Counter
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import sys

def sha(b):
    return hashlib.sha256(b).hexdigest()

def blob(b):
    return hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()

def pin(b):
    return {"bytes": len(b), "sha256": sha(b), "git_blob": blob(b)}

def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--bundle", type=Path, default=Path(__file__).resolve().parent)
    ap.add_argument("--out", type=Path)
    args = ap.parse_args()
    d = args.bundle
    old_a = (d / "inputs/accepted-component-audit.lean").read_text()
    old_p = (d / "inputs/accepted-component-parser.py").read_text()
    assert sha(old_a.encode()) == "1ca9feddc0c5b5ec7b53e8d3c83aaf9b909ac4f35f96fa2c7bb19462c3da5746"
    assert sha(old_p.encode()) == "30ff08e5f58c7db3c2a877a1d12661450b20f6aaec5fdd6d99635e4aa775ea3a"
    a = (d / "source/JainFirst/Pairwise/NativeCylindricalOriginalDirectionalAudit.lean").read_text()
    p_path = d / "verify_original_cylindrical_directional_audit_records.py"
    p = p_path.read_text()
    sub = json.loads((d / "SUBSTITUTIONS.json").read_text())
    pref = sub["audit_complete_prefix"]
    assert old_a.startswith(pref["from"]) and a.startswith(pref["to"])
    tail = old_a[len(pref["from"]):]
    for r in sub["audit_tail_literal_replacements"]:
        assert r["from"] in tail
        tail = tail.replace(r["from"], r["to"])
    assert a == pref["to"] + tail
    back = a[len(pref["to"]):]
    for r in reversed(sub["audit_tail_literal_replacements"]):
        assert r["to"] in back
        back = back.replace(r["to"], r["from"])
    assert pref["from"] + back == old_a
    assert pin(back.encode()) == sub["engine_checks"]["audit_old"]
    expected = old_p
    for r in sub["parser_complete_literal_replacements"]:
        assert expected.count(r["from"]) == 1
        expected = expected.replace(r["from"], r["to"])
    assert p == expected
    back_p = p
    for r in reversed(sub["parser_complete_literal_replacements"]):
        assert back_p.count(r["to"]) == 1
        back_p = back_p.replace(r["to"], r["from"])
    assert back_p == old_p
    assert p[p.index("def verify("):] == old_p[old_p.index("def verify("):]
    assert pin(p[p.index("def verify("):].encode()) == sub["engine_checks"]["parser_suffix"]
    assert pin(a.encode()) == sub["candidate_audit"] and pin(p.encode()) == sub["candidate_parser"]
    ast.parse(p); ast.parse(old_p)
    assert ast.dump(ast.parse(back_p)) == ast.dump(ast.parse(old_p))

    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("candidate_parser", p_path)
    mod = importlib.util.module_from_spec(spec)
    assert spec.loader is not None
    spec.loader.exec_module(mod)
    inv = mod.inventory(a)
    census = json.loads((d / "INVENTORY.json").read_text())
    assert inv["owners"] == census["owners"]
    assert inv["public"] == {r["name"]: {"module": r["module"], "kind": r["kind"]} for r in census["public"]}
    assert inv["private"] == {} and inv["public_bodies"] == [] and inv["private_bodies"] == [] and inv["structures"] == {}
    assert len(inv["owners"]) == 4 and len(inv["public"]) == 6
    assert Counter(r["kind"] for r in inv["public"].values()) == {"theorem": 6}
    assert len(re.findall(r"^public import JainFirst\.", a, re.M)) == 4
    assert len(re.findall(r"^import all JainFirst\.", a, re.M)) == 4
    negative = {}
    try:
        mod.verify("", inv)
    except (ValueError, KeyError) as e:
        negative["empty_log_rejected"] = type(e).__name__ + ": " + str(e)
    else:
        raise AssertionError("Empty log unexpectedly accepted")
    try:
        mod.inventory(a + "\n")
    except ValueError as e:
        negative["changed_audit_rejected"] = str(e)
    else:
        raise AssertionError("Changed audit unexpectedly accepted")

    pins = json.loads((d / "SOURCE-PINS.json").read_text())
    for row in pins["sources"]:
        b = (d / "source" / row["logical_path"]).read_bytes()
        assert pin(b) == {k: row[k] for k in ("bytes", "sha256", "git_blob")}
    closure = json.loads((d / "closure/dependency-summary.json").read_text())
    graph = (d / "closure/project-source-closure.jsonl").read_bytes()
    assert pin(graph)["sha256"] == closure["graph_sha256"] and len(graph) == closure["graph_bytes"]
    assert closure["source_written_inventory"] == census["source_written"]
    roots = json.loads((d / "ci/lean/contributions/continuation-original-cylindrical-directional-20261211-6e96.json").read_text())
    assert roots["roots"] == census["owners"]
    assert roots["audits"] == ["JainFirst.Pairwise.NativeCylindricalOriginalDirectionalAudit"]
    assert roots["action"] == "continuation-maps--breaking-sliced-inverse" and "actions" not in roots
    report = {
        "schema": "original-cylindrical-directional-static-checks-v1",
        "status": "PASS-static-source-and-specialization-only",
        "accepted_audit": pin(old_a.encode()), "accepted_parser": pin(old_p.encode()),
        "audit": pin(a.encode()), "parser": pin(p.encode()),
        "audit_complete_forward_and_reverse_exact": True,
        "parser_complete_forward_and_reverse_exact": True,
        "parser_verify_to_eof_exact": True, "python_ast_pass": True,
        "all_four_original_source_pin_checks": True,
        "source_inventory_matches_all_audit_tables": True,
        "direct_public_imports": 4, "direct_import_all": 4,
        "source_written_counts": census["source_written"],
        "generated_declaration_counts_assumed": False,
        "generated_declaration_count": None,
        "negative_static_checks": negative,
        "manifest_fresh_implementation_roots": 4, "manifest_fresh_audit_roots": 1,
        "singular_action_schema": True,
        "source_closure_graph_sha256": closure["graph_sha256"],
        "no_lean_lake_compiler_or_actual_audit_executed": True,
        "scope": "Frozen source, exact accepted engine specialization and static negative inputs only; no compiler receipt, emitted actual-origin count or full-contract mathematical acceptance."
    }
    out = json.dumps(report, indent=2) + "\n"
    if args.out:
        args.out.write_text(out)
    print(out, end="")

if __name__ == "__main__":
    main()
