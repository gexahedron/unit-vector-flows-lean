#!/usr/bin/env python3
"""Read-only replay of this source-only candidate's exact transformations.

This script is supplied unexecuted while the native host is unavailable.
It invokes no Lean/Lake/compiler, network request, Git write or receipt verifier.
"""
from pathlib import Path
from collections import Counter
import ast
import hashlib
import json
import re

HERE = Path(__file__).resolve().parent

def require(condition, message):
    if not condition:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def read(name):
    return (HERE / name).read_bytes()

def transform(text, groups, reverse=False):
    sequence = reversed(groups) if reverse else groups
    for row in sequence:
        before, after = (row["new"], row["old"]) if reverse else (row["old"], row["new"])
        require(text.count(before) == row["count"], "Replacement count differs: " + row["scope"])
        text = text.replace(before, after)
    return text

def mask_lean(text):
    out = []
    i = 0
    block = 0
    string = False
    line = False
    while i < len(text):
        c = text[i]
        pair = text[i:i + 2]
        if line:
            if c == "\n":
                line = False
                out.append(c)
            else:
                out.append(" ")
            i += 1
        elif block:
            if pair == "/-":
                block += 1
                out.extend("  ")
                i += 2
            elif pair == "-/":
                block -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif string:
            if c == "\\" and i + 1 < len(text):
                out.extend("  ")
                i += 2
            else:
                if c == '"':
                    string = False
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif pair == "--":
            line = True
            out.extend("  ")
            i += 2
        elif pair == "/-":
            block = 1
            out.extend("  ")
            i += 2
        elif c == '"':
            string = True
            out.append(" ")
            i += 1
        else:
            out.append(c)
            i += 1
    require(not block and not string, "Unclosed source comment/string")
    return "".join(out)

def main():
    binding = json.loads(read("BINDING.json"))
    registry = json.loads(read("SOURCE-REGISTRY.json"))
    inventory = json.loads(read("INVENTORY.json"))
    for item in binding["files"]:
        data = read(item["path"])
        require(len(data) == item["bytes"] and sha(data) == item["sha256"]
                and blob(data) == item["blob"], "Frozen file differs: " + item["path"])

    old_audit = read(binding["baseline_audit"]["path"]).decode()
    old_parser = read(binding["baseline_parser"]["path"]).decode()
    audit = read(binding["audit"]["path"]).decode()
    parser = read(binding["parser"]["path"]).decode()
    groups = binding["transformations"]
    require(transform(old_audit, groups["audit"]) == audit, "Audit forward differs")
    require(transform(audit, groups["audit"], True) == old_audit, "Audit inverse differs")
    require(transform(old_parser, groups["parser"]) == parser, "Parser forward differs")
    require(transform(parser, groups["parser"], True) == old_parser, "Parser inverse differs")
    normalized = transform(audit.split("  let kindOf :", 1)[1], groups["audit"][1:], True)
    require(normalized == old_audit.split("  let kindOf :", 1)[1], "Audit engine differs")
    require(parser[parser.index("def verify("):] == old_parser[old_parser.index("def verify("):],
            "Parser verify/main engine differs")

    public = []
    private = []
    local_count = 0
    proof_local_count = 0
    for source in registry["files"]:
        text = read(source["logical_path"]).decode()
        clean = mask_lean(text)
        require(not re.search(r"\b(sorry|admit|axiom)\b", clean), "Forbidden source command")
        declarations = []
        for m in re.finditer(r"^(private )?(theorem|def)\s+([^\s(:]+)", clean, re.M):
            declarations.append({
                "name": source["namespace"] + "." + m[3],
                "owner": source["owner"],
                "kind": "definition" if m[2] == "def" else "theorem",
                "private": bool(m[1]),
                "line": clean[:m.start()].count("\n") + 1,
            })
        expected = sorted(source["public"] + source["private"], key=lambda r: r["line"])
        require(declarations == expected, "Source declaration census differs: " + source["owner"])
        public.extend(r for r in declarations if not r["private"])
        private.extend(r for r in declarations if r["private"])
        local_count += len(list(re.finditer(r"^(private )?local instance\s+([^\s(:]+)", clean, re.M)))
        proof_local_count += len(list(re.finditer(r"\blet\s+_\s*:\s*[^:=\n]+", clean)))
    require(len(public) == 18 and Counter(r["kind"] for r in public) ==
            {"theorem": 15, "definition": 3}, "Public source census differs")
    require(len(private) == 3 and all(r["kind"] == "theorem" for r in private),
            "Private source census differs")
    require(local_count == 9 and proof_local_count == 20, "Written local-class census differs")

    ast.parse(parser)
    scope = {"__name__": "frozen_candidate_audit_parser"}
    exec(compile(parser, str(HERE / binding["parser"]["path"]), "exec"), scope)
    inv = scope["inventory"](audit)
    require(set(inv["owners"]) == set(inventory["owners"]), "Parser owner inventory differs")
    require(inv["public"] == {r["name"]: {"module": r["owner"], "kind": r["kind"]} for r in public},
            "Parser public inventory differs")
    require(inv["private"] == {r["name"]: {"module": r["owner"], "kind": r["kind"]} for r in private},
            "Parser private inventory differs")
    require(inv["public_bodies"] == inventory["full_public_body_contracts"],
            "Parser full-body inventory differs")
    for label, probe in [
        ("empty-original-log", lambda: scope["verify"]("", inv)),
        ("changed-audit-source", lambda: scope["inventory"](audit + "\n")),
    ]:
        try:
            probe()
        except ValueError:
            pass
        else:
            raise ValueError("Negative probe unexpectedly accepted: " + label)

    manifest = json.loads(read("manifest.json"))
    require(manifest["action"] == "continuation-maps--breaking-sliced-inverse"
            and "actions" not in manifest, "Manifest action contract differs")
    require(manifest["roots"] == inventory["owners"] and
            manifest["audits"] == ["JainFirst.Pairwise.NativeCompactAutonomousRetainedTargetAudit"],
            "Manifest fresh scope differs")
    print(json.dumps({
        "status": "PASS-static-candidate-replay",
        "audit_sha256": sha(audit.encode()), "parser_sha256": sha(parser.encode()),
        "public_heads": 18, "public_theorems": 15, "full_public_definition_bodies": 3,
        "private_theorems": 3, "local_instance_commands": 9, "proof_local_class_bindings": 20,
        "fresh_roots_including_audit": 5,
        "generated_origins": "Not forecast; actual compiler-origin audit still required.",
        "qualification": "Read-only static replay; no compiler, original receipts, runtime audit or mathematical acceptance.",
    }, indent=2, sort_keys=True))

if __name__ == "__main__":
    main()
