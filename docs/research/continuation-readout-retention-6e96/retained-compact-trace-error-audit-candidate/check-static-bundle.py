#!/usr/bin/env python3
"""Read-only static checks for the frozen retained compact trace-error packet.

Reads only the exact authored files in this packet. It emits a bounded pass/count
summary, never the full written inventory, source context, emitted Lean records,
or inherited/compiler payloads. It does not invoke Lean, Lake, a shell or network.
No fresh compilation, receipt acceptance or mathematical theorem is inferred.
"""
from pathlib import Path
from collections import Counter
import argparse
import ast
import hashlib
import json
import re

def require(value, message):
    if not value:
        raise ValueError(message)

def sha(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()

def compact(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"))

def read(root, rel):
    p = (root / rel).resolve()
    require(p.is_relative_to(root.resolve()), "Packet path escapes root")
    return p.read_text(encoding="utf-8")

def check_pin(text, p):
    raw = text.encode("utf-8")
    require(len(raw) == p["bytes"] and hashlib.sha256(raw).hexdigest() == p["sha256"],
            "Exact authored-file identity differs")
    blob = hashlib.sha1(("blob " + str(len(raw))).encode() + b"\x00" + raw).hexdigest()
    require(blob == p["blob"], "Git blob identity differs")

def mask_lean(s):
    # Restricted scanner for these frozen files, not a general Lean parser.
    out = []
    block = 0
    line = False
    string = False
    escape = False
    i = 0
    while i < len(s):
        c = s[i]
        n = s[i + 1] if i + 1 < len(s) else ""
        if line:
            out.append("\n" if c == "\n" else " ")
            if c == "\n":
                line = False
        elif block:
            if c == "/" and n == "-":
                block += 1
                out.extend("  ")
                i += 1
            elif c == "-" and n == "/":
                block -= 1
                out.extend("  ")
                i += 1
            else:
                out.append("\n" if c == "\n" else " ")
        elif string:
            out.append("\n" if c == "\n" else " ")
            if escape:
                escape = False
            elif c == "\\":
                escape = True
            elif c == '"':
                string = False
        elif c == "-" and n == "-":
            line = True
            out.extend("  ")
            i += 1
        elif c == "/" and n == "-":
            block = 1
            out.extend("  ")
            i += 1
        elif c == '"':
            string = True
            out.append(" ")
        else:
            out.append(c)
        i += 1
    require(not block and not string, "Unclosed authored comment or string")
    return "".join(out)

def scan_written(s):
    masked = mask_lean(s)
    lines, raw = masked.split("\n"), s.split("\n")
    starts = [0]
    for i, c in enumerate(s):
        if c == "\n":
            starts.append(i + 1)
    namespace = ""
    rows = []
    proof_locals = 0
    pattern = re.compile(r"^(private )?(local |scoped )?(theorem|lemma|def|abbrev|opaque|instance|structure|class|axiom|constant)\s+([A-Za-z_0-9.']+)")
    for li, line in enumerate(lines):
        if line.startswith("namespace "):
            namespace = line[len("namespace "):].strip()
        if re.search(r"\b(?:letI|haveI|let _\s*:|have _\s*:)", line):
            proof_locals += 1
        m = pattern.match(line)
        if not m:
            continue
        command, name = m[3], m[4]
        require(command in {"theorem", "lemma", "def", "instance"},
                "Unsupported written declaration command in frozen grammar")
        start = starts[li]
        at = start + m.end()
        depth = 0
        separator = None
        separator_kind = None
        while at < len(masked):
            c = masked[at]
            if c in "([{":
                depth += 1
            elif c in ")]}":
                depth -= 1
                require(depth >= 0, "Unbalanced declaration header")
            elif depth == 0 and masked.startswith(":=", at):
                if command not in {"theorem", "lemma"} or re.match(r":=\s*by\b", masked[at:]):
                    separator, separator_kind = at, ":="
                    break
            elif depth == 0 and re.match(r"\bwhere\b", masked[at:]):
                separator, separator_kind = at, "where"
                break
            at += 1
        require(separator is not None, "Missing top-level definition separator")
        body_line = li
        while body_line + 1 < len(starts) and starts[body_line + 1] <= separator:
            body_line += 1
        last = body_line
        stop = body_line + 1
        while stop < len(lines):
            if re.match(r"^\S", lines[stop]):
                break
            if lines[stop].strip():
                last = stop
            stop += 1
        end = starts[last] + len(raw[last])
        header = s[start:separator].rstrip()
        body = s[separator + len(separator_kind):end].rstrip()
        kind = ("theorem" if command in {"theorem", "lemma"} or
                (command == "instance" and re.search(r"\b(?:Fact|ProperSpace)\b", header)) else "definition")
        full_name = name[len("_root_."):] if name.startswith("_root_.") else namespace + "." + name
        rows.append({"name": full_name, "kind": kind, "private": bool(m[1]),
                     "instance": command == "instance", "header": header, "body": body})
    require(len(rows) == len({r["name"] for r in rows}), "Duplicate written names")
    return rows, proof_locals

def replay(original, candidate, derivation):
    current = original
    groups = []
    for entry in derivation["groups"]:
        g = dict(entry)
        if g.get("mode") == "prefix-before-kindOf":
            marker = "  let kindOf"
            require(original.count(marker) == candidate.count(marker) == 1,
                    "Ambiguous audit engine boundary")
            g["from"] = original[:original.index(marker)]
            g["to"] = candidate[:candidate.index(marker)]
        elif g.get("mode") == "written-inventory-block":
            start = "    require(len(owners) == len(set(owners))"
            stop = "\n    require(private == expected_private"
            require(original.count(start) == candidate.count(start) == 1 and
                    original.count(stop) == candidate.count(stop) == 1,
                    "Ambiguous parser inventory boundary")
            g["from"] = original[original.index(start):original.index(stop)]
            g["to"] = candidate[candidate.index(start):candidate.index(stop)]
        elif "mode" in g:
            raise ValueError("Unknown authored-block selector")
        if "mode" in g:
            require(sha(g["from"]) == g["from_sha256"] and
                    sha(g["to"]) == g["to_sha256"], "Authored block hash differs")
        groups.append(g)
    require(len(groups) == derivation["group_count"], "Derivation group count differs")
    require(sum(g["count"] for g in groups) == derivation["position_count"],
            "Derivation position count differs")
    for g in groups:
        require(current.count(g["from"]) == g["count"], "Forward substitution count differs")
        found = [m.start() for m in re.finditer(re.escape(g["from"]), current)]
        require(found == g["positions"], "Forward substitution positions differ")
        expected_after = []
        delta = len(g["to"]) - len(g["from"])
        for i, p in enumerate(found):
            expected_after.append(p + i * delta)
        require(expected_after == g["after_positions"], "Recorded replaced spans differ")
        current = current.replace(g["from"], g["to"])
    require(current == candidate, "Whole forward derivation differs")
    for g in reversed(groups):
        for p in reversed(g["after_positions"]):
            require(current[p:p + len(g["to"])] == g["to"], "Inverse replaced span differs")
            current = current[:p] + g["from"] + current[p + len(g["to"]):]
    require(current == original, "Whole inverse derivation differs")

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--packet", type=Path, default=Path(__file__).resolve().parent)
    args = parser.parse_args()
    root = args.packet.resolve()
    binding = json.loads(read(root, "BINDING.json"))
    summary = json.loads(read(root, "SOURCE-SUMMARY.json"))
    audit = read(root, binding["candidate"]["audit"]["staged_path"])
    checker = read(root, binding["candidate"]["parser"]["staged_path"])
    manifest_text = read(root, binding["candidate"]["manifest"]["staged_path"])
    baseline_audit = read(root, binding["baseline"]["accepted_audit"]["staged_path"])
    baseline_parser = read(root, binding["baseline"]["accepted_parser"]["staged_path"])
    immediate_audit = read(root, binding["baseline"]["immediate_audit"]["staged_path"])
    immediate_parser = read(root, binding["baseline"]["immediate_parser"]["staged_path"])
    for text, pin in [
        (audit, binding["candidate"]["audit"]), (checker, binding["candidate"]["parser"]),
        (manifest_text, binding["candidate"]["manifest"]),
        (baseline_audit, binding["baseline"]["accepted_audit"]),
        (baseline_parser, binding["baseline"]["accepted_parser"]),
        (immediate_audit, binding["baseline"]["immediate_audit"]),
        (immediate_parser, binding["baseline"]["immediate_parser"])
    ]:
        check_pin(text, pin)
        require(all(ord(c) <= 0xffff for c in text), "Non-BMP positional source needs review")
    replay(baseline_audit, audit, binding["audit_derivation"])
    replay(baseline_parser, checker, binding["parser_derivation"])
    replay(immediate_audit, audit, binding["immediate_audit_derivation"])
    replay(immediate_parser, checker, binding["immediate_parser_derivation"])
    marker = "  let kindOf"
    core = audit[audit.index(marker):]
    for before, after in [
        ("RETAINED_COMPACT_TRACE_ERROR_", "ORIGINAL_COMPONENT_"),
        ("Retained-compact-trace-error", "Original-component"),
        ("retained-compact-trace-error", "original-component"),
        ("ten-owner retained compact trace-error audit", "three-owner original component attachment audit"),
        ("Every explicit private contract is required; generated origins remain exhaustive.",
         "This package has no explicit private helper contracts; generated origins are still exhaustive."),
        ("retained compact trace-error package", "original component attachment package")
    ]:
        core = core.replace(before, after)
    require(core == baseline_audit[baseline_audit.index(marker):], "Accepted audit core differs")
    require(checker[checker.index("def verify"):] == baseline_parser[baseline_parser.index("def verify"):],
            "Accepted complete parser verification engine differs")
    ast.parse(checker)
    scope = {"__name__": "trace_error_parser_static_review"}
    exec(compile(checker, "<reviewed-trace-error-parser>", "exec"), scope)
    inventory = scope["inventory"](audit)
    written_public, written_private, bodies = {}, {}, []
    named_instances = proof_locals = 0
    for owner in summary["owners"]:
        source = read(root, owner["staged_path"])
        check_pin(source, owner)
        rows, local_count = scan_written(source)
        # The exact complete authored file is pinned above. Complete headers and
        # bodies are parsed internally; no extracted inventory or per-declaration
        # fingerprint table is emitted or required as a published artifact.
        require(all(r["header"] and r["body"] for r in rows),
                "Incomplete written header or body")
        for r in rows:
            target = written_private if r["private"] else written_public
            require(r["name"] not in target, "Duplicate cross-owner contract")
            target[r["name"]] = {"module": owner["module"], "kind": r["kind"]}
            if r["kind"] == "definition":
                require(not r["private"], "Unexpected private definition")
                bodies.append(r["name"])
        counts = {
            "public_theorems": sum(not r["private"] and r["kind"] == "theorem" for r in rows),
            "public_definitions": sum(not r["private"] and r["kind"] == "definition" for r in rows),
            "private_theorems": sum(r["private"] and r["kind"] == "theorem" for r in rows),
            "private_definitions": sum(r["private"] and r["kind"] == "definition" for r in rows),
            "full_definition_bodies": sum(r["kind"] == "definition" for r in rows),
            "named_instances": sum(r["instance"] for r in rows),
            "proof_local_instance_commands": local_count,
        }
        require(all(owner[k] == v for k, v in counts.items()), "Per-owner written census differs")
        named_instances += counts["named_instances"]
        proof_locals += local_count
    require(inventory["public"] == written_public and inventory["private"] == written_private,
            "Audit contract inventory differs from exact written declarations")
    require(inventory["public_bodies"] == bodies and inventory["private_bodies"] == [],
            "Full definition-body inventory differs")
    require(named_instances == 13 and proof_locals == 7, "Local-instance census differs")
    manifest = json.loads(manifest_text)
    require(manifest == {
        "name": binding["scope"]["manifest_name"],
        "roots": binding["scope"]["owners"],
        "audits": [binding["scope"]["audit"]],
        "action": "continuation-maps--breaking-sliced-inverse"
    }, "Standalone manifest differs")
    prefix = scope["PREFIX"]
    require(prefix == "RETAINED_COMPACT_TRACE_ERROR_", "Parser prefix differs")
    emits = set(re.findall(r'emitType "([A-Z_]+)"', audit))
    emits.update(re.findall(r'logInfo m!"RETAINED_COMPACT_TRACE_ERROR_([A-Z_]+)', audit))
    require(emits == set(scope["TAGS"]), "Emitted/parser record kinds differ")
    require(all(x.startswith(prefix) for x in re.findall(r'logInfo m!"([A-Z_]+)', audit)),
            "Mixed emitted record prefix")
    try:
        scope["inventory"](audit + "\n")
    except ValueError:
        pass
    else:
        raise ValueError("Changed audit source was accepted")
    try:
        scope["verify"]("", inventory)
    except ValueError:
        pass
    else:
        raise ValueError("Missing emitted records were accepted")
    print(json.dumps({
        "status": "PASS-static-authored-source-only",
        "owners": 10, "fresh_roots": 11, "public": 32, "private": 15,
        "definition_bodies": 3, "named_instances": 13, "proof_local_instances": 7,
        "audit_groups": 7, "audit_positions": 58, "parser_groups": 4, "parser_positions": 4,
        "accepted_engine_reverse": True, "record_kind_prefix_agreement": True,
        "source_contract_coverage": "whole-source-pins-and-balanced-written-census; no inventory export",
        "qualification": "No compiler, receipt, transitive closure or mathematical acceptance is inferred."
    }, sort_keys=True))

if __name__ == "__main__":
    main()
