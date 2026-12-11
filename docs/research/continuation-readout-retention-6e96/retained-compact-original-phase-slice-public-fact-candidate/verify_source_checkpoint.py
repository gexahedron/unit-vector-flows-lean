#!/usr/bin/env python3
"""Read exact public source files and print a bounded checkpoint summary only.

No Lean/Lake process is run and no receipt is issued. Exact source hashes bind
the separately reviewed source census. Do not emit expanded headers, bodies,
contexts, compiler records, original logs, inherited inventories or archives.
This source comparison does not replace mathematical or compiler review.
"""
from pathlib import Path
import argparse
import ast
import hashlib
import json
import re

def require(condition, message):
    if not condition:
        raise ValueError(message)

def digest(data):
    return hashlib.sha256(data).hexdigest()

def read_pinned(path, pin):
    data = path.read_bytes()
    require(len(data) == pin["bytes"] and digest(data) == pin["sha256"],
            "Source pin differs: " + str(path))
    return data.decode("utf-8")

def section(text, start, stop):
    require(text.count(start) == 1, "Nonunique section start")
    a = text.index(start)
    return text[a:text.index(stop, a + len(start))]

def rows(text):
    pattern = (r"\(" + chr(96) + r"([A-Za-z_0-9.]+), " + chr(96) +
               r'([A-Za-z_0-9.]+), "(theorem|definition|inductive)"\)')
    found = re.findall(pattern, text)
    require(len(found) == len({row[0] for row in found}), "Duplicate audit contract")
    return {name: (owner, kind) for name, owner, kind in found}

def inventory(text):
    return (rows(section(text, "  let required :", "  let contractDefinitions :")),
            rows(section(text, "  let requiredPrivate :", "  let privateContractDefinitions :")))

def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--repo-root", type=Path, default=Path.cwd())
    args = ap.parse_args()
    root = args.repo_root.resolve()
    here = Path(__file__).resolve().parent
    pins = json.loads((here / "SOURCE-PINS.json").read_text())
    norms = json.loads((here / "CORE-NORMALIZATIONS.json").read_text())
    candidate = root / pins["candidate_prefix"] / "source"
    frozen = root / pins["frozen_prefix"]
    facts = {}
    for row in pins["owners"]:
        old = read_pinned(frozen / row["path"], row["old"])
        new = read_pinned(candidate / row["path"], row["new"])
        before = row["old_instance_line"]
        require(before.startswith("private local instance ") and old.count(before) == 1,
                "Original numerical Fact command differs")
        require(new == old.replace(before, before.removeprefix("private "), 1),
                "Change exceeds the existing numerical Fact visibility modifier")
        facts[row["fact"]] = row["owner"]
    audit = read_pinned(candidate / pins["audit"]["path"], pins["audit"]["new"])
    old_audit = read_pinned(frozen / pins["audit"]["path"], pins["audit"]["old"])
    parser = read_pinned(candidate / pins["parser"]["path"], pins["parser"]["new"])
    old_parser = read_pinned(frozen / pins["parser"]["path"], pins["parser"]["old"])
    eight_audit = read_pinned(root / pins["frozen_eight_root_audit"]["path"],
                              pins["frozen_eight_root_audit"])
    eight_parser = read_pinned(root / pins["frozen_eight_root_parser"]["path"],
                               pins["frozen_eight_root_parser"])
    ast.parse(parser)
    old_public, old_private = inventory(old_audit)
    new_public, new_private = inventory(audit)
    moved = {name: value for name, value in old_private.items()
             if name.rsplit(".", 1)[-1] in facts}
    require(len(moved) == 10 and all(kind == "theorem" and facts[name.rsplit(".", 1)[-1]] == owner
            for name, (owner, kind) in moved.items()), "Moved Fact inventory differs")
    require(new_public == old_public | moved and
            new_private == {name: value for name, value in old_private.items() if name not in moved},
            "Audit changes a mathematical contract")
    require(len(new_public) == 37 and len(new_private) == 32,
            "Named contract census differs")
    for start, stop in [
        ("  let owners :", "  let required :"),
        ("  let contractDefinitions :", "  let requiredPrivate :"),
        ("  let privateContractDefinitions :", "  let structureContracts :")]:
        require(section(audit, start, stop) == section(old_audit, start, stop),
                "Owner or definition-body inventory changed")
    def core(text):
        value = text[text.index("  let kindOf :"):]
        for old, new, replacement in norms:
            value = value.replace(old, replacement).replace(new, replacement)
        return value
    value = core(audit)
    require(value == core(eight_audit) and
            digest(value.encode()) == pins["normalized_core"]["sha256"],
            "Operative origin/contract/body/axiom audit changed")
    tails = [text[text.index("def verify("):] for text in (parser, old_parser, eight_parser)]
    require(tails[0] == tails[1] == tails[2] and
            digest(tails[0].encode()) == pins["parser_verify_to_eof"]["sha256"],
            "Record consistency logic changed")
    require("PREFIX = 'RETAINED_COMPACT_ORIGINAL_PHASE_SLICE_'" in parser and
            "RETAINED_COMPACT_SAME_PACKET_" not in audit, "Record prefix differs")
    manifest = json.loads(read_pinned(candidate / pins["manifest"]["path"], pins["manifest"]))
    require(manifest["roots"] == [row["owner"] for row in pins["owners"]] and
            manifest["audits"] == ["JainFirst.Pairwise.NativeRetainedCompactOriginalPhaseSliceAudit"] and
            manifest["action"] == "continuation-maps--breaking-sliced-inverse",
            "Contribution scope differs")
    print(json.dumps({"status": "PASS: source checkpoint only",
        "reviewed_source_census": pins["reviewed_census"],
        "fresh_roots": 11, "visibility_only_changes": 10,
        "operative_audit_core_unchanged": True, "record_parser_tail_unchanged": True,
        "Lean_compilation_or_acceptance_claimed": False}, sort_keys=True))

if __name__ == "__main__":
    main()
