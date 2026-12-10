#!/usr/bin/env python3
"""Check this lane's actual common-wrapper receipts and RELATIVE_IDENTITY audit.

Read-only: never runs Lean/Lake, repairs caches, changes status, or publishes.
Reuse the existing audit parser's typed JSON/count helpers and ci.digest.
A successful result validates compiler evidence and transcript consistency only.
The actual retained local producer is adopted in source. The action remains Open
pending compiled-source, exhaustive-audit and independent original-contract acceptance.
"""
from __future__ import annotations

import argparse
from collections import Counter
import hashlib
import importlib.util
import json
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

PREFIX = "JainFirst.Unconditional.RelativeIdentityRegularity."
ACTION = "continuation-analysis--identity-face-regularity"
SPEC = "ci/lean/contributions/relative-identity-regularity-20261210-aa86.json"
INVENTORY = "docs/validation/relative-identity-aa86/public-inventory.json"
FACETS = (".olean", ".olean.private", ".olean.server", ".ilean", ".ir", ".ir.sig")
EXPECTED_KINDS = {"theorem": 66, "definition": 11, "inductive": 2, "constructor": 2}
ALLOWED = {"propext", "Classical.choice", "Quot.sound"}


def load_module(name, path):
    spec = importlib.util.spec_from_file_location(name, path)
    result = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(result)
    return result


def git(repo, *args):
    return subprocess.check_output(
        ["git", "--no-optional-locks", "-c", "core.fsmonitor=false", "-C", str(repo), *args])


def verify(repo, run, commit):
    if not re.fullmatch(r"[0-9a-f]{40}", commit):
        raise ValueError("Pass a full immutable source commit")
    if git(repo, "rev-parse", "HEAD").decode().strip() != commit:
        raise ValueError("Worktree HEAD differs from the requested source commit")
    for path in ("tools/lean/ci.py", "tools/lean/continuation_limit_uniqueness_audit_268b.py"):
        if (repo / path).read_bytes() != git(repo, "show", commit + ":" + path):
            raise ValueError("Verification helper differs from committed source: " + path)
    common = load_module("identity_common_ci", repo / "tools/lean/ci.py")
    helper = load_module("identity_existing_audit_helpers",
                        repo / "tools/lean/continuation_limit_uniqueness_audit_268b.py")
    require = helper.require
    digest = common.digest
    require(bool(re.fullmatch(r"[0-9a-f]{40}", commit)), "Pass a full immutable source commit")
    require(git(repo, "rev-parse", "HEAD").decode().strip() == commit,
            "Worktree HEAD differs from the requested source commit")

    def read(path):
        return json.loads(path.read_text(), object_pairs_hook=helper.unique_object,
                          parse_constant=helper.reject_constant)

    def committed(path):
        data = (repo / path).read_bytes()
        require(data == git(repo, "show", commit + ":" + path),
                "Uncommitted/current-head source mismatch: " + path)
        return hashlib.sha256(data).hexdigest()

    checked_tools = {}
    for path in ("tools/lean/ci.py", "tools/lean/local_ci.py", "tools/lean/lean_gate.py",
                 "tools/lean/continuation_limit_uniqueness_audit_268b.py", SPEC, INVENTORY):
        checked_tools[path] = committed(path)
    spec, inventory = read(repo / SPEC), read(repo / INVENTORY)
    require(spec["action"] == ACTION, "Wrong contribution action")
    require(len(spec["roots"]) == len(set(spec["roots"])) == 15, "Expected fifteen roots")
    require(spec["audits"] == [PREFIX + "Audit"], "Wrong audit root")
    owners = {row["module"]: row for row in inventory["origins"]}
    require(len(owners) == 15 and set(owners) == set(spec["roots"]),
            "Manifest/source origin inventory mismatch")
    required = {row["name"]: (row["module"], row["kind"])
                for row in inventory["required_public"]}
    require(len(required) == len(inventory["required_public"]) == 81,
            "Expected 81 distinct reviewed public heads")
    require(dict(Counter(kind for _, kind in required.values())) == EXPECTED_KINDS,
            "Reviewed declaration-kind inventory changed")
    contracts = set(inventory["expanded_definitions"])
    require(len(contracts) == len(inventory["expanded_definitions"]) == 11,
            "Expected 11 distinct expanded definitions")
    require(contracts == {name for name, (_, kind) in required.items() if kind == "definition"},
            "Expanded definitions do not cover the public definitions")
    for owner, row in owners.items():
        require(row["path"] == owner.replace(".", "/") + ".lean", "Wrong origin path")
        require(committed(row["path"]) == row["sha256"], "Source inventory hash mismatch")
        source = helper.strip_comments_and_strings((repo / row["path"]).read_text())
        require(not re.search(r"\b(?:sorry|admit|axiom|unsafe|partial)\b", source),
                "Prohibited implementation token: " + owner)
        stack, declared_heads = [], {}
        for line in source.splitlines():
            scope = re.match(r"\s*(namespace|section)(?:\s+([\w.]+))?", line)
            if scope:
                stack.append((scope[1], scope[2] or ""))
                continue
            if re.match(r"\s*end(?:\s|$)", line):
                require(stack, "Unexpected scope close: " + owner)
                stack.pop()
                continue
            head = re.match(r"\s*(?:@\[[^\]]+\]\s*)*"
                            r"(?:(public|protected|noncomputable|nonrec)\s+)*"
                            r"(def|theorem|structure)\s+([\w.]+)", line)
            if head:
                name = ".".join(n for kind, n in stack if kind == "namespace") + "." + head[3]
                kind = {"def": "definition", "theorem": "theorem", "structure": "inductive"}[head[2]]
                require(name not in declared_heads, "Duplicate source declaration: " + name)
                declared_heads[name] = (owner, kind)
                if kind == "inductive":
                    declared_heads[name + ".mk"] = (owner, "constructor")
        require(declared_heads == {n: v for n, v in required.items() if v[0] == owner},
                "Source-declared public head inventory differs: " + owner)
    audit_source = repo / ((PREFIX + "Audit").replace(".", "/") + ".lean")
    declared = re.findall(r'\(\x60([^\x60]+), \x60([^\x60]+), "(theorem|definition|inductive|constructor)"\)',
                          audit_source.read_text())
    require(len(declared) == len(required) and
            {name: (owner, kind) for name, owner, kind in declared} == required,
            "Audit required-name/module/kind array differs from reviewed inventory")

    plan, summary = read(run / "plan.json"), read(run / "summary.json")
    results, inherited = read(run / "strict-results.json"), read(run / "strict-inherited.json")
    roots = set(spec["roots"] + spec["audits"])
    require(plan["schema"] == summary["schema"] == "jain-lean-checkpoint-v1", "Wrong schema")
    require(plan["source_commit"] == commit and plan["action"] == ACTION, "Wrong source/action")
    require(set(plan["roots"]) == roots and len(plan["roots"]) == len(roots),
            "Plan does not cover exactly this contribution")
    require(plan["audits"] == results["audits"] == spec["audits"], "Audit plan mismatch")
    require(summary["plan"] == plan, "Summary carries another plan")
    require(summary["status"] == "strict-roots-passed-review-required" and
            type(summary["exit_code"]) is int and summary["exit_code"] == 0,
            "No successful fresh common-wrapper run")
    require(results["acceptance"] == "compiler-results-only-independent-audit-review-required",
            "Wrong receipt acceptance boundary")
    require(inherited["inputs_stable"] is True and
            set(inherited["owned_roots"]) == roots, "Unstable/incomplete fresh namespace")
    identity = summary["identity"]
    require(identity["schema"] == "jain-lean-checkpoint-v1", "Wrong compiler identity schema")
    configs = {path: committed(path) for path in common.CONFIGS}
    require(identity["configuration"] == configs, "Build configuration differs from current head")
    require(set(plan["source_sha256"]) == roots, "Plan source hashes incomplete")
    for module in roots:
        path = module.replace(".", "/") + ".lean"
        require(committed(path) == plan["source_sha256"][module], "Plan source binding mismatch")
    records = helper.index_rows(results["records"], "module", "strict receipts")
    require(set(records) == roots, "Missing or unexpected fresh-root receipt")
    borrowed = inherited["borrowed"]
    owned_stems = {m.replace(".", "/") for m in roots}
    for path, metadata in borrowed.items():
        relative = Path(path).relative_to(run / "strict").as_posix()
        require(not any(relative.startswith(stem + ".") for stem in owned_stems),
                "Cached owned output leaked into the fresh namespace")
        require(isinstance(metadata.get("sha256"), str) and metadata.get("source"),
                "Malformed borrowed dependency provenance")
    seen_hashes = {}

    def verify_bytes(path, expected):
        path = Path(path)
        key = str(path)
        if key not in seen_hashes:
            seen_hashes[key] = digest(path)
        require(seen_hashes[key] == expected, "Evidence/input bytes changed: " + key)

    checked_outputs = 0
    for module, row in records.items():
        require(row["status"] == "passed" and type(row["exit_code"]) is int and
                row["exit_code"] == 0 and row["inputs_stable"] is True,
                "Failed, blocked, or unstable fresh root: " + module)
        require(row["source_sha256"] == plan["source_sha256"][module], "Receipt source mismatch")
        command = row["compiler_command"]
        stem = module.replace(".", "/")
        expected_args = ["-DwarningAsError=true", "-j1", command[3], "-o",
                         str(run / "strict" / (stem + ".olean")), "-i",
                         str(run / "strict" / (stem + ".ilean")), str(repo / (stem + ".lean"))]
        require(len(command) == 9 and re.fullmatch(r"-M[1-9][0-9]*", command[3]) and
                command[1:] == expected_args, "Nonstandard strict compiler invocation: " + module)
        require(row["command"][1:] == command[1:], "Gate/compiler arguments differ")
        verify_bytes(Path(command[0]).resolve(), identity["compiler_sha256"])
        require(row["compiler_sha256"] == identity["compiler_sha256"], "Compiler hash mismatch")
        verify_bytes(Path(row["command"][0]).resolve(), checked_tools["tools/lean/lean_gate.py"])
        log = run / "logs" / (module + ".log")
        verify_bytes(log, row["log_sha256"])
        expected_outputs = {"strict/" + stem + facet for facet in FACETS}
        require(set(row["outputs_sha256"]) == expected_outputs, "Incomplete six-facet output")
        for path, value in row["outputs_sha256"].items():
            parts = PurePosixPath(path)
            require(not parts.is_absolute() and ".." not in parts.parts, "Unsafe output path")
            verify_bytes(run / path, value)
            checked_outputs += 1
        require(isinstance(row["imports_sha256"], dict) and row["imports_sha256"],
                "Missing import fingerprints")
        for path, value in row["imports_sha256"].items():
            target = Path(path)
            if path in borrowed:
                require(borrowed[path]["sha256"] == value, "Borrowed import fingerprint differs")
                # The wrapper deletes the temporary hard links after strict compilation.
                verify_bytes(borrowed[path]["source"], value)
            else:
                verify_bytes(target, value)

    audit_log = run / "logs" / (PREFIX + "Audit.log")
    rows = {kind: [] for kind in ("PUBLIC", "CONTRACT", "AXIOMS", "ORIGIN", "TOTAL")}
    pattern = re.compile(r"\bRELATIVE_IDENTITY_(PUBLIC|CONTRACT|AXIOMS|ORIGIN|TOTAL)\s+(\{.*\})\s*$")
    for number, line in enumerate(audit_log.read_text().splitlines(), 1):
        require(not re.search(r"(^error:|:\d+:\d+: error:)", line) and
                "declaration uses 'sorry'" not in line, "Error diagnostic in audit log")
        if "RELATIVE_IDENTITY_" not in line:
            continue
        match = pattern.search(line)
        require(match is not None, "Malformed audit marker at line " + str(number))
        row = json.loads(match[2], object_pairs_hook=helper.unique_object,
                         parse_constant=helper.reject_constant)
        require(isinstance(row, dict), "Non-object audit row")
        rows[match[1]].append(row)
    require(len(rows["TOTAL"]) == 1, "Missing or duplicate completed audit TOTAL")
    public = helper.index_rows(rows["PUBLIC"], "name", "PUBLIC")
    bodies = helper.index_rows(rows["CONTRACT"], "name", "CONTRACT")
    declarations = helper.index_rows(rows["AXIOMS"], "name", "AXIOMS")
    origins = helper.index_rows(rows["ORIGIN"], "module", "ORIGIN")
    require(set(public) == set(required) and set(bodies) == contracts and
            set(origins) == set(owners) and set(required) <= set(declarations),
            "Audit public/contract/origin coverage mismatch")
    for name, row in declarations.items():
        require(row["module"] in owners and row["kind"] in helper.KINDS, "Wrong origin/kind")
        helper.boolean(row, "private", name)
        helper.boolean(row, "exported", name)
        require(helper.boolean(row, "required_public", name) == (name in required),
                "Incorrect public-head marker")
        helper.natural(row, "type_fingerprint", name)
        require(helper.strings(row, "axioms", name) <= ALLOWED, "Nonstandard recursive axiom")
    for name, (owner, kind) in required.items():
        row, actual = public[name], declarations[name]
        require(row["module"] == actual["module"] == owner and
                row["kind"] == actual["kind"] == kind, "Public type provenance mismatch")
        require(actual["exported"] and not actual["private"], "Required head is not public")
        require(helper.natural(row, "type_fingerprint", name) == actual["type_fingerprint"],
                "Public/actual-origin type fingerprint mismatch")
        helper.strings(row, "level_parameters", name)
        helper.complete_text(row, "type", name)
    for name, row in bodies.items():
        require(row["module"] == required[name][0], "Expanded definition owner mismatch")
        helper.natural(row, "body_fingerprint", name)
        helper.complete_text(row, "body", name)

    def check_summary(row, actual, heads, label):
        kinds = Counter(kind for _, kind in heads.values())
        expected = {"declarations": len(actual), "private": sum(r["private"] for r in actual),
                    "exported": sum(r["exported"] for r in actual), "required_public": len(heads),
                    "required_theorems": kinds["theorem"], "required_definitions": kinds["definition"],
                    "required_inductives": kinds["inductive"]}
        helper.check_counts(row, expected, label)
        axioms = set().union(*(set(r["axioms"]) for r in actual))
        require(helper.strings(row, "distinct_axioms", label) == axioms, "Axiom summary mismatch")

    for owner, row in origins.items():
        actual = [r for r in declarations.values() if r["module"] == owner]
        require(actual, "Empty actual-origin enumeration")
        check_summary(row, actual, {n: v for n, v in required.items() if v[0] == owner}, owner)
    total = rows["TOTAL"][0]
    check_summary(total, list(declarations.values()), required, "TOTAL")
    require(helper.natural(total, "modules", "TOTAL") == 15 and
            helper.strings(total, "allowed_axioms", "TOTAL") == ALLOWED, "Wrong total/allowlist")
    return {"status": "compiler-evidence-and-audit-transcript-checked",
            "source_commit": commit, "run": str(run), "fresh_roots": len(records),
            "verified_output_facets": checked_outputs, "origins": 15, "required_public": 81,
            "expanded_definitions": 11, "actual_origin_declarations": len(declarations),
            "observed_axioms": sorted(total["distinct_axioms"]),
            "audit_log_sha256": digest(audit_log),
            "verification_helpers_sha256": checked_tools,
            "action_remains_open": True, "producer_adoption_in_source": True,
            "selected_local_packet_contract_review_required": True,
            "limitation": "Authentic cache/source admission and independent mathematical review remain separate. This does not accept or change the blueprint action."}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, required=True)
    parser.add_argument("--run", type=Path, required=True)
    parser.add_argument("--source-commit", required=True)
    parser.add_argument("--output", type=Path)
    args = parser.parse_args()
    try:
        report = verify(args.repo.resolve(), args.run.resolve(), args.source_commit)
        code = 0
    except (OSError, ValueError, KeyError, TypeError, IndexError, subprocess.SubprocessError) as error:
        report = {"status": "rejected", "error": str(error), "action_remains_open": True}
        code = 1
    rendered = json.dumps(report, indent=2, sort_keys=True) + "\n"
    if args.output:
        args.output.parent.mkdir(parents=True, exist_ok=True)
        args.output.write_text(rendered)
    print(rendered, end="")
    return code


if __name__ == "__main__":
    raise SystemExit(main())

