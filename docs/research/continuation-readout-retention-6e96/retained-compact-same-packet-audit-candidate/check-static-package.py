#!/usr/bin/env python3
"""Read-only static check of the prospective same-packet source bundle.
No Lean, Lake, compiler, cache, receipt, Git mutation or network call is made.
Run this file from its extracted research package. This prepared checker has
not been executed in the offline authoring session.
"""
from pathlib import Path
from collections import Counter
import ast
import hashlib
import json
import re
import runpy

ROOT = Path(__file__).resolve().parent

def need(test, message):
    if not test:
        raise ValueError(message)

def raw(path):
    return (ROOT / path).read_bytes()

def text(path):
    return raw(path).decode("utf-8")

def read_json(path):
    return json.loads(text(path))

def digest(data):
    return hashlib.sha256(data).hexdigest()

def blob(data):
    header = ("blob " + str(len(data)) + "\0").encode()
    return hashlib.sha1(header + data).hexdigest()

def check_pin(path, expected):
    data = raw(path)
    need(len(data) == expected["bytes"], "byte size: " + path)
    need(digest(data) == expected["sha256"], "SHA256: " + path)
    need(blob(data) == expected["blob"], "Git blob: " + path)

def positions(value, part):
    result, pos = [], 0
    while True:
        pos = value.find(part, pos)
        if pos < 0:
            return result
        result.append(pos)
        pos += len(part)

def transforms(base, spec, wanted):
    need(all(ord(c) <= 0xffff for c in base + wanted), "non-BMP transformation input")
    current = base
    need(len(spec["groups"]) == spec["group_count"], "transformation group total")
    total = 0
    for group in spec["groups"]:
        before, after = group["from"], group["to"]
        need(before and before != after, "empty/identity replacement")
        hits = positions(current, before)
        need(hits == group["positions"] and len(hits) == group["count"],
             "exact forward positions: " + group["id"])
        expected_after = [p + i * (len(after) - len(before)) for i, p in enumerate(hits)]
        need(expected_after == group["after_positions"], "exact after positions")
        current = current.replace(before, after)
        total += len(hits)
    need(total == spec["position_count"] and current == wanted, "whole forward transform")
    for group in reversed(spec["groups"]):
        for pos in reversed(group["after_positions"]):
            need(current[pos:pos + len(group["to"])] == group["to"], "reverse slice")
            current = current[:pos] + group["from"] + current[pos + len(group["to"]):]
    need(current == base, "whole inverse transform")

def normalized_tail(source, groups):
    value = source[source.index("  let kindOf"):]
    # Long scope labels precede their shorter package-label substrings.
    for group in sorted(groups, key=lambda g: -len(g["to"])):
        value = value.replace(group["to"], group["from"])
    return value

def fails(action, context):
    try:
        action()
    except (ValueError, KeyError, TypeError, json.JSONDecodeError):
        return
    raise ValueError("negative case unexpectedly accepted: " + context)

def main():
    binding = read_json("BINDING.json")
    inventory = read_json("INVENTORY.json")
    registry = read_json("SOURCE-REGISTRY.json")
    prefix_report = read_json("PREFIX-RECONCILIATION.json")
    for entry in binding["bound_files"]:
        check_pin(entry["path"], entry)
    for section in ("audit", "parser"):
        spec = binding[section]
        check_pin(spec["baseline_file"], spec["baseline_pin"])
        check_pin(spec["candidate_file"], spec["candidate_pin"])
        transforms(text(spec["baseline_file"]), spec, text(spec["candidate_file"]))
    old_derivation = read_json(binding["template"]["derivation_file"])
    for section in ("audit", "parser"):
        original_path = binding["accepted_baseline"][section + "_file"]
        check_pin(original_path, binding["accepted_baseline"][section + "_pin"])
        template_path = binding[section]["baseline_file"]
        transforms(text(original_path), old_derivation[section], text(template_path))

    audit = text(binding["audit"]["candidate_file"])
    parser = text(binding["parser"]["candidate_file"])
    baseline_audit = text(binding["accepted_baseline"]["audit_file"])
    baseline_parser = text(binding["accepted_baseline"]["parser_file"])
    template_audit = text(binding["audit"]["baseline_file"])
    core = normalized_tail(audit, binding["audit"]["groups"][8:])
    need(core == template_audit[template_audit.index("  let kindOf"):], "pending template audit core")
    for group in sorted(old_derivation["audit"]["groups"][8:], key=lambda g: -len(g["to"])):
        core = core.replace(group["to"], group["from"])
    need(core == baseline_audit[baseline_audit.index("  let kindOf"):], "accepted audit core")
    tail = parser[parser.index("def verify("):]
    need(tail == baseline_parser[baseline_parser.index("def verify("):], "accepted parser verify-to-EOF")
    need(digest(core.encode()) == binding["audit"]["verification_core"]["sha256"], "core pin")
    need(digest(tail.encode()) == binding["parser"]["verification_function_and_tail"]["sha256"], "tail pin")
    ast.parse(parser)

    sources = {}
    for entry in registry["sources"]:
        path = entry["logical"]
        check_pin(path, entry)
        sources[entry["module"]] = raw(path)
    contracts = inventory["contracts"]
    need(len({r["name"] for r in contracts}) == 41 == len(contracts), "written head inventory")
    need(Counter((r["private"], r["kind"]) for r in contracts) ==
         {(False, "theorem"): 14, (False, "definition"): 2,
          (True, "theorem"): 13, (True, "definition"): 12}, "written kind/visibility census")
    defs = {r["name"]: r for r in inventory["definition_bodies"]}
    need(len(defs) == 14 and set(defs) == {r["name"] for r in contracts if r["kind"] == "definition"},
         "all definition bodies")
    for row in contracts:
        data = sources[row["owner"]]
        r = row["byte_range"]
        header = data[r["start"]:r["separator"]].decode().rstrip()
        command = data[r["start"]:r["end"]].decode().rstrip()
        need(header == row["header"] and digest(header.encode()) == row["header_sha256"], "full source header")
        need(len(header.encode()) == row["header_bytes"], "header bytes")
        need(digest(command.encode()) == row["command_sha256"] and
             len(command.encode()) == row["command_bytes"], "source command range")
        need(data[r["separator"]:r["body_start"]].decode() == row["separator"], "header separator")
        if row["kind"] == "definition":
            body = data[r["body_start"]:r["end"]].decode().rstrip()
            need(body == defs[row["name"]]["body"], "full definition body")
            need(digest(body.encode()) == defs[row["name"]]["body_sha256"] and
                 len(body.encode()) == defs[row["name"]]["body_bytes"], "body hash/bytes")
    local = inventory["named_local_instances"]
    need(len(local) == 17 and all(r["private"] for r in local), "all private named instances")
    need(Counter(r["kind"] for r in local) == {"theorem": 7, "definition": 10}, "Fact/data instance census")
    need(len(inventory["proof_local_class_bindings"]) == 24, "proof-local census")
    for row in inventory["proof_local_class_bindings"]:
        source_lines = raw(row["source_file"]).decode().splitlines()
        chosen = "\n".join(source_lines[row["line"] - 1:row["line"] - 1 + len(row["text"].splitlines())])
        need(chosen == row["text"] and digest(chosen.encode()) == row["sha256"], "proof-local source binding")
    for owner in inventory["owners"]:
        source_lines = raw(owner["source_file"]).decode().splitlines()
        for row in owner["source_context"]:
            chosen = "\n".join(source_lines[row["line"] - 1:row["line"] - 1 + len(row["text"].splitlines())])
            need(chosen == row["text"] and digest(chosen.encode()) == row["sha256"], "source context")

    module = runpy.run_path(str(ROOT / binding["parser"]["candidate_file"]), run_name="same_packet_static_parser")
    inv = module["inventory"](audit)
    expected_public = {r["name"]: {"module": r["owner"], "kind": r["kind"]}
                       for r in contracts if not r["private"]}
    expected_private = {r["name"]: {"module": r["owner"], "kind": r["kind"]}
                        for r in contracts if r["private"]}
    need(inv["public"] == expected_public and inv["private"] == expected_private, "independent written census vs parser")
    need(set(inv["public_bodies"]) == {r["name"] for r in contracts if not r["private"] and r["kind"] == "definition"},
         "public body census")
    need(set(inv["private_bodies"]) == {r["name"] for r in contracts if r["private"] and r["kind"] == "definition"},
         "private body census")
    prefix = module["PREFIX"]
    dynamic = re.findall(r'emitType "([A-Z_]+)"', audit)
    emitted = re.findall(r'logInfo m!"([A-Z_]+)([^"]*)"', audit)
    need(all(label.startswith(prefix) for label, _ in emitted), "all emitted prefixes")
    need([label for label, rest in emitted if rest.startswith("{tag}")] == [prefix], "dynamic prefix")
    static = [label[len(prefix):] for label, rest in emitted if not rest.startswith("{tag}")]
    need(set(dynamic + static) == set(module["TAGS"]), "all nine record kinds")
    need(prefix == prefix_report["candidate"]["parser_prefix"] ==
         prefix_report["candidate"]["emitted_prefix"] == "RETAINED_COMPACT_SAME_PACKET_", "matched prefix identity")
    fails(lambda: module["inventory"](audit + "\n"), "changed audit source")
    fails(lambda: module["verify"]("", inv), "missing every record")
    fails(lambda: module["verify"](prefix + "BOGUS {}\n", inv), "unknown record kind")
    fails(lambda: module["verify"]("PRESCRIBED_COMPACT_ENDPOINT_OPERATOR__PUBLIC {}\n", inv), "old mismatched prefix")
    manifest = read_json(registry["contribution"]["manifest"])
    need(manifest["roots"] == inv["owners"] and
         manifest["audits"] == ["JainFirst.Pairwise.NativeRetainedCompactSamePacketAudit"], "eight-root manifest")
    need(manifest["action"] == "continuation-maps--breaking-sliced-inverse", "singular action")
    print(json.dumps({"status": "PASS-static-source-package-only", "owners": 7, "fresh_roots": 8,
                      "public": 16, "private": 25, "bodies": 14, "named_instances": 17,
                      "proof_local_bindings": 24, "record_kinds": len(module["TAGS"]),
                      "qualification": "No Lean/Lake/receipt or genuine emitted-contract acceptance."}, indent=2))

if __name__ == "__main__":
    main()
