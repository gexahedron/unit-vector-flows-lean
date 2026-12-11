#!/usr/bin/env python3
"""Read-only reproduction of a frozen prospective audit specialization.

This script runs no Lean/Lake/compiler/cache command. Its presence is not
an execution record: the author prepared it while the native host was offline.
"""
import ast
import hashlib
import importlib.util
import json
from pathlib import Path
import sys

sys.dont_write_bytecode = True
ROOT = Path(__file__).resolve().parent

def require(condition, message):
    if not condition:
        raise ValueError(message)

def sha(data):
    return hashlib.sha256(data).hexdigest()

def read(path):
    raw = (ROOT / path).read_bytes()
    text = raw.decode("utf-8")
    require(text.encode("utf-8") == raw, "Noncanonical UTF-8: " + path)
    return raw, text

def load(path):
    return json.loads(read(path)[1])

def pinned(row, path=None):
    path = path or row["path"]
    raw, text = read(path)
    require(len(raw) == row["bytes"] and sha(raw) == row["sha256"],
            "Byte/hash mismatch: " + path)
    expected = row.get("git_blob", row.get("blob"))
    if expected:
        actual = hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()
        require(actual == expected, "Git blob mismatch: " + path)
    return text

def reverse(text, replacements):
    for row in reversed(replacements):
        require(text.count(row["to"]) == row["count"], "Inverse multiplicity changed")
        text = text.replace(row["to"], row["from"])
    return text

def main():
    prov, inventory = load("CHECK-PROVENANCE.json"), load("INVENTORY.json")
    audit = pinned(prov["audit"])
    parser_path = prov["parser"]["path"]
    parser_text = pinned(prov["parser"])
    manifest = json.loads(pinned(prov["manifest"]))
    template = prov["reviewed_template"]
    old_audit = pinned(template["audit"], template["audit"]["local_copy"])
    old_parser = pinned(template["parser"], template["parser"]["local_copy"])
    for row in prov["sources"]:
        pinned(row, row["logical_path"])
    marker = prov["mechanism"]["audit_core_marker"]
    require(audit.count(marker) == old_audit.count(marker) == 1, "Ambiguous audit core")
    core = marker + audit.split(marker, 1)[1]
    old_core = marker + old_audit.split(marker, 1)[1]
    reconstructed = reverse(core, prov["mechanism"]["audit_core_substitutions"])
    require(reconstructed == old_core, "Audit mechanism differs")
    require(sha(old_core.encode()) == prov["mechanism"]["audit_core_normalized_sha256"],
            "Original mechanism hash differs")
    require(reverse(parser_text, prov["mechanism"]["parser_substitutions"]) == old_parser,
            "Parser inverse differs")
    marker = prov["mechanism"]["parser_verify_marker"]
    require(parser_text.count(marker) == old_parser.count(marker) == 1,
            "Ambiguous parser verifier")
    suffix = marker + parser_text.split(marker, 1)[1]
    require(suffix == marker + old_parser.split(marker, 1)[1], "Verifier suffix differs")
    require(sha(suffix.encode()) == prov["mechanism"]["parser_verify_suffix_sha256"],
            "Verifier suffix hash differs")
    ast.parse(parser_text, filename=parser_path)
    ast.parse(old_parser, filename=template["parser"]["local_copy"])
    owners = [row["module"] for row in inventory["owners"]]
    require(set(manifest) == {"action", "roots", "audits"} and
            manifest["action"] == "continuation-maps--breaking-sliced-inverse" and
            manifest["roots"] == owners and
            manifest["audits"] == ["JainFirst.Unconditional.ContinuationBreakingSlicedInverse.GaugeTransportAudit"],
            "Manifest scope/schema differs")
    spec = importlib.util.spec_from_file_location("frozen_gauge_transport_parser", ROOT / parser_path)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    observed = module.inventory(audit)
    expected_public = {row["name"]: {"module": row["module"], "kind": row["kind"]}
                       for row in inventory["required_public"]}
    require(observed["owners"] == owners and observed["public"] == expected_public and
            observed["private"] == {} and observed["public_bodies"] == [] and
            observed["private_bodies"] == [] and observed["structures"] == {},
            "Parser inventory differs from exact source inventory")
    for label, call in [
            ("empty original log", lambda: module.verify("", observed)),
            ("changed audit source", lambda: module.inventory(audit + "\n")),
            ("unknown record marker", lambda: module.verify("GAUGE_TRANSPORT_UNKNOWN {}\n", observed))]:
        try:
            call()
        except (ValueError, KeyError):
            pass
        else:
            raise ValueError("Negative probe unexpectedly passed: " + label)
    print(json.dumps({"status": "PASS-read-only-static-reconstruction",
        "owners": len(owners), "required_public": len(expected_public),
        "explicit_private": 0, "public_bodies": 0, "structure_contracts": 0,
        "source_local_instance_commands": inventory["source_counts"]["local_instance_commands"],
        "audit_sha256": sha(audit.encode()), "parser_sha256": sha(parser_text.encode()),
        "audit_core_exact_inverse": True, "parser_exact_inverse": True,
        "parser_verify_suffix_unchanged": True, "python_ast_parsed": True,
        "negative_probes": ["empty original log", "changed audit source", "unknown record marker"],
        "qualification": "Static checks only; no Lean, generated count, fresh receipt or mathematical acceptance."},
        indent=2, sort_keys=True))

if __name__ == "__main__":
    main()
