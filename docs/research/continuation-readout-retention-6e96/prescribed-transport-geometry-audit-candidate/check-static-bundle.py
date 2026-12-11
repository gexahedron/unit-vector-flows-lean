#!/usr/bin/env python3
"""Read-only static review of this frozen research bundle. No Lean or Lake."""
from pathlib import Path
import argparse
import ast
from collections import Counter
import hashlib
import json
import runpy
import re

def require(condition, message):
    if not condition:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def read_pin(root, relative, pin):
    data = (root / relative).read_bytes()
    require(len(data) == pin["bytes"] and sha(data) == pin["sha256"]
            and blob(data) == pin["git_blob"], "File pin mismatch: " + relative)
    return data.decode("utf-8")

def positions(text, needle):
    require(bool(needle), "Empty transformation needle")
    result, start = [], 0
    while True:
        found = text.find(needle, start)
        if found < 0:
            return result
        result.append(found)
        start = found + len(needle)

def replay(original, current, record):
    require(all(ord(c) <= 0xffff for c in original + current),
            "Transformation offsets need scalar/code-unit agreement")
    value = original
    for group in record["groups"]:
        before, after = group["from"], group["to"]
        found = positions(value, before)
        require(found == group["positions"] and len(found) == group["count"],
                "Forward positions differ: " + group["id"])
        expected_after = [p + i * (len(after) - len(before))
                          for i, p in enumerate(found)]
        require(expected_after == group["after_positions"],
                "Inverse position declaration differs: " + group["id"])
        value = value.replace(before, after)
    require(value == current, "Whole-file forward reconstruction differs")
    for group in reversed(record["groups"]):
        for position in reversed(group["after_positions"]):
            before, after = group["from"], group["to"]
            require(value[position:position + len(after)] == after,
                    "Inverse slice differs: " + group["id"])
            value = value[:position] + before + value[position + len(after):]
    require(value == original, "Whole-file reverse reconstruction differs")
    require(len(record["groups"]) == record["group_count"]
            and sum(g["count"] for g in record["groups"]) == record["position_count"],
            "Transformation counts differ")

def mask_comments_and_strings(source):
    out, i, depth, line_comment, string = [], 0, 0, False, False
    while i < len(source):
        c = source[i]
        n = source[i + 1] if i + 1 < len(source) else ""
        if line_comment:
            out.append("\n" if c == "\n" else " ")
            if c == "\n":
                line_comment = False
            i += 1
        elif depth:
            if c + n == "/-":
                depth += 1
                out.extend("  ")
                i += 2
            elif c + n == "-/":
                depth -= 1
                out.extend("  ")
                i += 2
            else:
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif string:
            if c == "\\":
                out.append(" ")
                i += 1
                if i < len(source):
                    out.append("\n" if source[i] == "\n" else " ")
                    i += 1
            else:
                if c == '"':
                    string = False
                out.append("\n" if c == "\n" else " ")
                i += 1
        elif c + n == "--":
            line_comment = True
            out.extend("  ")
            i += 2
        elif c + n == "/-":
            depth += 1
            out.extend("  ")
            i += 2
        elif c == '"':
            string = True
            out.append(" ")
            i += 1
        else:
            out.append(c)
            i += 1
    require(not depth and not string, "Unterminated Lean lexical region")
    return "".join(out)

def scan(source, owner):
    masked = mask_comments_and_strings(source)
    raw, lines = source.split("\n"), masked.split("\n")
    scopes, declarations, local_instances, proof_local = [], [], [], []
    for i, line in enumerate(lines):
        found = re.fullmatch(r"namespace ([A-Za-z0-9_.]+)\s*", line)
        if found:
            scopes.append(("namespace", found[1]))
            continue
        found = re.fullmatch(r"section(?: ([A-Za-z0-9_]+))?\s*", line)
        if found:
            scopes.append(("section", found[1]))
            continue
        found = re.fullmatch(r"end(?: ([A-Za-z0-9_.]+))?\s*", line)
        if found:
            require(bool(scopes), "Unmatched source end")
            scope = scopes.pop()
            require(not found[1] or scope[1] == found[1], "Source scope mismatch")
            continue
        found = re.match(r"(?:(private|public) )?(?:(local) )?"
                         r"(theorem|def|instance) ([A-Za-z0-9_.]+)", line)
        if found:
            end = i + 1
            while end < len(lines) and (not lines[end].strip()
                                       or lines[end][0].isspace()):
                end += 1
            command = "\n".join(raw[i:end]).rstrip() + "\n"
            if found[3] == "theorem":
                match = re.search(r"\s:= by(?:\s|$)", command)
                require(match is not None, "No theorem proof separator")
                cut = match.start()
            else:
                candidates = []
                at = command.find(" :=")
                if at >= 0:
                    candidates.append(at)
                match = re.search(r"\bwhere\s*\n", command)
                if match:
                    candidates.append(match.start())
                require(bool(candidates), "No definition body separator")
                cut = min(candidates)
            header = command[:cut].rstrip()
            kind = "theorem" if found[3] == "theorem" else "definition"
            if found[3] == "instance":
                if re.search(r"\bFact\b", header):
                    kind = "theorem"
                else:
                    require(bool(re.search(r"\bNormedSpace\b", header)),
                            "Unclassified explicit instance")
            name = ".".join([n for k, n in scopes if k == "namespace"] + [found[4]])
            row = dict(name=name, owner=owner, kind=kind, private=found[1] == "private",
                       source_command_kind=found[3], local_attribute=bool(found[2]),
                       line=i + 1, header=header,
                       header_sha256=sha(header.encode()),
                       complete_command_sha256=sha(command.encode()))
            if kind == "definition":
                row["definition_command"] = command
            declarations.append(row)
            if found[3] == "instance":
                local_instances.append(row)
        if re.match(r"\s+(?:(?:letI|haveI)\b|let(?:\s+_)?\s*:)", line):
            proof_local.append(dict(line=i + 1, source=raw[i]))
    require(not scopes, "Unclosed source scope")
    require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|partial)\b", masked),
            "Forbidden implementation placeholder or declaration modifier")
    return declarations, local_instances, proof_local

def main():
    args = argparse.ArgumentParser(description=__doc__)
    args.add_argument("--bundle", type=Path, default=Path(__file__).resolve().parent)
    root = args.parse_args().bundle
    registry = json.loads((root / "SOURCE-REGISTRY.json").read_text())
    binding = json.loads((root / "BINDING.json").read_text())
    index = json.loads((root / "SOURCE-DECLARATIONS.json").read_text())
    declarations, local_instances, proof_local = [], [], []
    for item, contract in zip(registry["implementation_sources"], index["files"], strict=True):
        source = read_pin(root, item["logical_path"], item)
        declared = json.loads(read_pin(root, contract["path"], contract))
        rows, instances, locals_ = scan(source, item["module"])
        require(rows == declared["declarations"], "Written source census differs")
        require(locals_ == declared["proof_local_instance_bindings"],
                "Proof-local binding census differs")
        declarations.extend(rows)
        local_instances.extend(instances)
        proof_local.extend(locals_)
    audit = read_pin(root, registry["audit"]["logical_path"], registry["audit"])
    parser = read_pin(root, registry["parser"]["logical_path"], registry["parser"])
    manifest = json.loads(read_pin(root, registry["manifest"]["logical_path"],
                                  registry["manifest"]))
    original_audit = read_pin(root, "baseline/NativeSelectedMovingEndpointAudit.lean",
                              binding["audit"]["original"])
    original_parser = read_pin(root, "baseline/verify_moving_endpoint_directional_audit_records.py",
                               binding["parser"]["original"])
    replay(original_audit, audit, binding["audit"])
    replay(original_parser, parser, binding["parser"])
    core = original_audit[original_audit.index("  let kindOf :"):]
    for group in binding["audit"]["groups"][8:]:
        core = core.replace(group["from"], group["to"])
    require(core == audit[audit.index("  let kindOf :"):], "Audit scanner core changed")
    require(original_parser[original_parser.index("def verify(log_text, inv):"):]
            == parser[parser.index("def verify(log_text, inv):"):],
            "Parser verification tail changed")
    ast.parse(parser)
    ast.parse(Path(__file__).read_text())
    namespace = runpy.run_path(str(root / registry["parser"]["logical_path"]))
    inv = namespace["inventory"](audit)
    public = {d["name"]: dict(module=d["owner"], kind=d["kind"])
              for d in declarations if not d["private"]}
    private = {d["name"]: dict(module=d["owner"], kind=d["kind"])
               for d in declarations if d["private"]}
    require(inv["public"] == public and inv["private"] == private,
            "Audit inventory differs from source declarations")
    require(inv["public_bodies"] == [d["name"] for d in declarations
                                    if not d["private"] and d["kind"] == "definition"]
            and inv["private_bodies"] == [d["name"] for d in declarations
                                         if d["private"] and d["kind"] == "definition"],
            "Complete body inventory differs")
    require(len(local_instances) == 6 and len(proof_local) == 8,
            "Source-written instance metadata differs")
    require(manifest["roots"] == [x["module"] for x in registry["implementation_sources"]]
            and manifest["audits"] == [registry["audit"]["logical_path"][:-5].replace("/", ".")]
            and manifest["action"] == "continuation-maps--breaking-sliced-inverse"
            and "actions" not in manifest, "Manifest scope or action schema differs")
    for operation in [lambda: namespace["verify"]("", inv),
                      lambda: namespace["inventory"](audit + "\n")]:
        try:
            operation()
        except ValueError:
            pass
        else:
            raise ValueError("Required negative rejection failed")
    print(json.dumps({
        "status": "PASS-static-source-audit-specialization",
        "implementation_roots": len(registry["implementation_sources"]),
        "audit_roots": len(manifest["audits"]),
        "public": dict(Counter(d["kind"] for d in declarations if not d["private"])),
        "private": dict(Counter(d["kind"] for d in declarations if d["private"])),
        "local_instance_commands": len(local_instances),
        "proof_local_bindings": len(proof_local),
        "whole_forward_reverse": True,
        "audit_scanner_core_unchanged_after_declared_labels": True,
        "parser_verify_tail_byte_identical": True,
        "negative_rejections": ["empty actual audit", "changed audit source"],
        "generated_origin_counts": "Unspecified; the actual fresh audit is authoritative.",
        "qualification": "Static text/AST checks only; no Lean, Lake, cache or compiler action."
    }, sort_keys=True, indent=2))

if __name__ == "__main__":
    main()
