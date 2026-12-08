#!/usr/bin/env python3
"""Run the conservative source gate with one exact, independently reviewed tools change.

PR 95 changes namespace seeding and inherited-artifact bookkeeping. It does not
change this contribution's mathematical sources. The actual resumed compiler
receipts keep the frozen pre-PR-95 common driver and one scoped namespace seeder.
This program permits only the exact old/new ci.py and test_ci.py byte pairs
reviewed below; every other conservative-gate error remains fatal.
"""

import argparse
import hashlib
import json
from pathlib import Path
import subprocess
import sys


BASE = "28e7ad7d9c7aaceeaf6aabf8ccfbd2420077ce4b"
CONSERVATIVE_SHA256 = "f975f0c8c57d8aba5287962cdbc171850331ce369b1f703abd201c84eb39660e"
REVIEWED_TOOLS = {
    "tools/lean/ci.py": {
        "baseline_git_blob": "55c8876f993cbe6f9e2cff80b95c30e3c0c565dd",
        "baseline_sha256": "058834b6314028acea11e6f29a29b2f91796624c0554d73260ab5860d90f5b41",
        "incoming_git_blob": "e54aab6a61d786c96d0ea94301f92240e4296ae5",
        "incoming_sha256": "8acf5bb0d143e712ac10061b4020c562c4ace0e749f4c41df753af29580335be",
    },
    "tools/lean/test_ci.py": {
        "baseline_git_blob": "b5f73c67840a0a49e85f61eed5947871774bf924",
        "baseline_sha256": "884791f856a64622ee3789a2bbdc4f88ea99180b4f818d1be47b2832c878e109",
        "incoming_git_blob": "a6ca7cc50bb351ac2a5550554af934b46737ac0b",
        "incoming_sha256": "864244e4be09e4a3d1589b16e6f8bbd8ff185ec9869ddbdf246ab6d9b4dd3f49",
    },
}


def sha(path):
    return hashlib.sha256(Path(path).read_bytes()).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--incoming", required=True)
    parser.add_argument("--require-owned-present", action="store_true")
    parser.add_argument("--output", required=True, type=Path)
    args = parser.parse_args()
    conservative = Path(__file__).with_name("check_main_compatibility.py")
    if sha(conservative) != CONSERVATIVE_SHA256:
        raise ValueError("The reviewed conservative checker changed")
    args.output.parent.mkdir(parents=True, exist_ok=True)
    conservative_output = args.output.with_name(args.output.stem + "-conservative.json")
    command = [sys.executable, str(conservative), "--repo", str(args.repo),
               "--base", BASE, "--incoming", args.incoming,
               "--output", str(conservative_output)]
    if args.require_owned_present:
        command.append("--require-owned-present")
    completed = subprocess.run(command, check=False, capture_output=True, text=True)
    if completed.returncode not in (0, 1) or not conservative_output.is_file():
        raise ValueError("The conservative checker did not produce a valid report: "
                         + completed.stdout + completed.stderr)
    original = json.loads(conservative_output.read_text())
    errors = []
    tools = {}
    for path, expected in REVIEWED_TOOLS.items():
        observed = {}
        for label, ref in (("baseline", BASE), ("incoming", original["incoming_commit"])):
            data = subprocess.check_output(["git", "-C", str(args.repo), "show", ref + ":" + path])
            blob = hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()
            observed[label + "_git_blob"] = blob
            observed[label + "_sha256"] = hashlib.sha256(data).hexdigest()
        tools[path] = {"expected": expected, "observed": observed, "matched": observed == expected}
        if observed != expected:
            errors.append("A reviewed tooling byte pair changed: " + path)
    allowed = "Fixed source/configuration changed: tools/lean/ci.py"
    remaining = [error for error in original["errors"] if error != allowed]
    if original["errors"].count(allowed) != 1:
        errors.append("The source gate did not report exactly the expected ci.py change")
    errors.extend(remaining)
    report = {
        "check": "conservative-source-gate-with-exact-reviewed-PR95-tooling",
        "reviewer": "review_recovery",
        "baseline_commit": BASE,
        "incoming_commit": original["incoming_commit"],
        "require_owned_present": args.require_owned_present,
        "conservative_report": str(conservative_output),
        "conservative_report_sha256": sha(conservative_output),
        "conservative_errors": original["errors"],
        "discharged_error": allowed if not errors else None,
        "reviewed_tooling_change": {
            "pull_request": "https://github.com/gexahedron/unit-vector-flows-lean/pull/95",
            "change_commit": "1026a2e85342d6277b9fb79c512ee7967bbd1ea0",
            "merge_commit": "bffdbfbab9c62ca918b38514d963d3dd49827270",
            "files": tools,
            "source_review": "Private namespace dependency seeding excludes every owned basename.* output; inherited companions are bound and checked, cleaned after checking, and excluded from checkpoint-owned output export.",
            "compiler_receipt_policy": "Retain the frozen common ci.py byte identity for this contribution's resumed checks, with exactly one scoped namespace seeder. Do not combine old and PR95 seeders.",
            "tests_run_by_this_reviewer": False,
        },
        "baseline_lean_sources_checked": original["baseline_lean_sources_checked"],
        "changed_baseline_lean_sources": original["changed_baseline_lean_sources"],
        "additive_incoming_lean_sources": original["additive_incoming_lean_sources"],
        "owned_sources": original["owned_sources"],
        "fixed_sources_and_configuration": original["fixed_sources_and_configuration"],
        "errors": errors,
        "passed": not errors,
        "acceptance_scope": "Git byte compatibility and the exact reviewed tools-only exception. No compiler, artifact, axiom, or mathematical acceptance.",
        "checker_sha256": sha(__file__),
    }
    args.output.write_text(json.dumps(report, indent=2, sort_keys=True) + "\n")
    print(json.dumps({"passed": report["passed"], "incoming": report["incoming_commit"],
                      "unchanged_baseline_lean_sources": report["baseline_lean_sources_checked"],
                      "additive_lean_sources": len(report["additive_incoming_lean_sources"]),
                      "errors": errors, "output": str(args.output)}, indent=2))
    return 0 if report["passed"] else 1


if __name__ == "__main__":
    raise SystemExit(main())
