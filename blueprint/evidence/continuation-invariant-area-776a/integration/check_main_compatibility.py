#!/usr/bin/env python3
"""Conservative Git-byte compatibility gate for this isolated contribution.

This verifies incoming main against the source baseline used by the compiler
receipts. It accepts additive peer Lean modules, but refuses any modification
or removal of a baseline Lean source, build configuration, or reviewed paper.
It also rejects any incoming collision with this contribution's exact sources.
It does not replace fresh compilation or the independent mathematical review.
"""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess


OWNED = [
    "JainFirst/Pairwise/NativeContinuationEndpointInvariantAreaSides.lean",
    "JainFirst/Pairwise/NativeContinuationEndpointInvariantArea.lean",
    "JainFirst/Pairwise/NativeContinuationEndpointInvariantAreaBranes.lean",
    "JainFirst/Pairwise/NativeContinuationEndpointInvariantAreaApplication.lean",
    "JainFirst/Pairwise/NativeContinuationEndpointInvariantAreaAudit.lean",
    "ci/lean/contributions/continuation-invariant-area-20261207-776a.json",
    "blueprint/evidence/continuation-invariant-area-776a/referee/Check.lean",
]
FIXED = [
    "AGENTS.md", "lean-toolchain", "lakefile.toml", "lakefile.lean",
    "lake-manifest.json", "tools/lean/ci.py", ".github/workflows/lean-ci.yml",
    "docs/build-cache.md", "ci/lean/README.md",
    "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex",
]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--base", required=True)
    parser.add_argument("--incoming", required=True)
    parser.add_argument("--require-owned-present", action="store_true",
                        help="For a published proof head or merged main, require every owned source")
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()

    def git(*words):
        return subprocess.check_output(
            ["git", "-C", str(args.repo), *words], text=True
        ).strip()

    base = git("rev-parse", "--verify", args.base + "^{commit}")
    incoming = git("rev-parse", "--verify", args.incoming + "^{commit}")

    def tree(commit):
        raw = git("ls-tree", "-rz", commit)
        result = {}
        for item in raw.split("\0"):
            if not item:
                continue
            header, path = item.split("\t", 1)
            mode, kind, oid = header.split()
            result[path] = {"mode": mode, "kind": kind, "oid": oid}
        return result

    before, after = tree(base), tree(incoming)
    old_lean = {
        p: v for p, v in before.items()
        if (p.startswith("JainFirst/") and p.endswith(".lean"))
        or p == "JainFirst.lean"
    }
    changed = [p for p, v in old_lean.items() if after.get(p) != v]
    added = sorted(
        p for p in after if p.startswith("JainFirst/")
        and p.endswith(".lean") and p not in before
    )
    errors = []
    if changed:
        errors.append("Baseline Lean sources changed; inspect the actual dependency closure")
    configuration = {}
    for path in FIXED:
        configuration[path] = {
            "baseline": before.get(path), "incoming": after.get(path),
            "unchanged": before.get(path) == after.get(path),
        }
        if before.get(path) != after.get(path):
            errors.append("Fixed source/configuration changed: " + path)
    owned = {}
    for path in OWNED:
        data = (args.repo / path).read_bytes()
        oid = hashlib.sha1(
            b"blob " + str(len(data)).encode() + b"\0" + data
        ).hexdigest()
        expected = {"mode": "100644", "kind": "blob", "oid": oid}
        current = after.get(path)
        compatible = current == expected or (
            current is None and not args.require_owned_present
        )
        owned[path] = {
            "source_sha256": hashlib.sha256(data).hexdigest(),
            "expected_git_blob": expected,
            "incoming_git_blob": current,
            "compatible": compatible,
        }
        if not compatible:
            errors.append("Incoming source is missing or differs from this contribution: " + path)
    result = {
        "check": "conservative-baseline-source-and-owned-path-compatibility",
        "baseline_commit": base, "incoming_commit": incoming,
        "require_owned_present": args.require_owned_present,
        "baseline_lean_sources_checked": len(old_lean),
        "changed_baseline_lean_sources": sorted(changed),
        "additive_incoming_lean_sources": added,
        "fixed_sources_and_configuration": configuration,
        "owned_sources": owned,
        "errors": errors, "passed": not errors,
        "acceptance_scope": "Git byte compatibility only; compilation and mathematical acceptance are separate",
        "checker_sha256": hashlib.sha256(Path(__file__).read_bytes()).hexdigest(),
    }
    args.output.parent.mkdir(parents=True, exist_ok=True)
    args.output.write_text(json.dumps(result, indent=2, sort_keys=True) + "\n")
    print(json.dumps({
        "passed": result["passed"], "baseline": base, "incoming": incoming,
        "baseline_lean_sources_checked": len(old_lean),
        "additive_lean_sources": len(added), "errors": errors,
    }))
    raise SystemExit(0 if result["passed"] else 1)


if __name__ == "__main__":
    main()
