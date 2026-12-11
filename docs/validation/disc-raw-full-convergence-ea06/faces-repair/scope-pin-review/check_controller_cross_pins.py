#!/usr/bin/env python3
"""Static source-pin check only; no controller execution, Lean or network."""
import argparse
import ast
import hashlib
import json
from pathlib import Path
import re
import sys

BASE = "tools/lean/disc_raw_full_convergence_ea06_hosted.py"
STAGED = "tools/lean/disc_raw_full_convergence_ea06_staged.py"
WORKFLOW = ".github/workflows/disc-raw-full-convergence-ea06.yml"
SCOPE = "tools/lean/disc_raw_full_convergence_ea06_native_retry.json"
CACHE = "tools/lean/disc_raw_full_convergence_ea06_prerequisite_cache.py"
CACHE_SHA = "aa5270c01051b41bbc35c5491786a84967619e0531f3987832282f1649b2d714"


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def constants(raw, names):
    found = {}
    for node in ast.parse(raw).body:
        if isinstance(node, ast.Assign) and len(node.targets) == 1:
            name = node.targets[0]
            if isinstance(name, ast.Name) and name.id in names:
                if name.id in found:
                    raise ValueError("Repeated inspected constant: " + name.id)
                found[name.id] = ast.literal_eval(node.value)
    if set(found) != set(names):
        raise ValueError("Missing inspected constants")
    return found


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--controller-root", type=Path, required=True)
    parser.add_argument("--expected-proof", required=True)
    parser.add_argument("--report", type=Path, required=True)
    args = parser.parse_args()
    root, report = args.controller_root.resolve(), args.report.resolve()
    if report.exists() or report.is_relative_to(root):
        raise ValueError("Report must be new and outside the inspected controller")
    if re.fullmatch(r"[0-9a-f]{40}", args.expected_proof) is None:
        raise ValueError("Expected proof must be an immutable Git commit")
    files = {name: (root / name).read_bytes() for name in (BASE, STAGED, WORKFLOW, SCOPE, CACHE)}
    base = constants(files[BASE], ("PROOF", "NATIVE_RETRY_SCOPE", "NATIVE_RETRY_SCOPE_SHA256",
        "OWNED", "EXTRA", "BASELINE_ROOTS", "EXTERNAL_ROOTS"))
    staged = constants(files[STAGED], ("BASE_HELPER", "BASE_SHA", "BASE_WORKFLOW",
        "BASE_WORKFLOW_SHA", "WORKFLOW", "REUSE_HELPER"))
    scope = json.loads(files[SCOPE])
    checks = []

    def check(name, expected, actual):
        checks.append({"check": name, "expected": expected, "actual": actual,
                       "passed": expected == actual})

    check("base native retry scope path", SCOPE, base["NATIVE_RETRY_SCOPE"])
    check("base native retry scope digest", digest(files[SCOPE]), base["NATIVE_RETRY_SCOPE_SHA256"])
    check("staged base path", BASE, staged["BASE_HELPER"])
    check("staged base digest", digest(files[BASE]), staged["BASE_SHA"])
    check("staged workflow paths", [WORKFLOW, WORKFLOW], [staged["WORKFLOW"], staged["BASE_WORKFLOW"]])
    check("staged workflow digest", digest(files[WORKFLOW]), staged["BASE_WORKFLOW_SHA"])
    check("retained cache helper path", CACHE, staged["REUSE_HELPER"])
    check("retained cache helper bytes", CACHE_SHA, digest(files[CACHE]))
    check("base proof identity", args.expected_proof, base["PROOF"])
    check("scope proof identity", args.expected_proof, scope["proof_commit"])
    check("workflow proof checkout identity", [args.expected_proof],
          re.findall(r"(?m)^\s+ref: ([0-9a-f]{40})\s*$", files[WORKFLOW].decode()))
    for field, key in (("owned_roots", "OWNED"), ("prerequisites", "EXTRA"),
                       ("baseline_roots", "BASELINE_ROOTS"), ("external_roots", "EXTERNAL_ROOTS")):
        check("scope " + field, base[key], scope[field])
    hashes = {name: digest(raw) for name, raw in files.items()}
    check("inspected files stable", hashes, {name: digest((root / name).read_bytes()) for name in files})
    passed = all(row["passed"] for row in checks)
    value = {"schema": "ea06-disc-raw-static-controller-cross-pins/v1",
        "result": "cross-pins-consistent" if passed else "cross-pin-mismatch",
        "expected_proof": args.expected_proof, "source_sha256": digest(Path(__file__).read_bytes()),
        "controller_files_sha256": hashes, "checks": checks,
        "acceptance": "none; static literal and source-byte checks only; no controller, compiler or packet execution"}
    report.parent.mkdir(parents=True, exist_ok=True)
    with report.open("x") as stream:
        json.dump(value, stream, indent=2, sort_keys=True)
        stream.write("\n")
    print(json.dumps({"result": value["result"], "checks": len(checks),
        "failed": [row["check"] for row in checks if not row["passed"]],
        "report_sha256": digest(report.read_bytes())}))
    return 0 if passed else 1


if __name__ == "__main__":
    sys.exit(main())
