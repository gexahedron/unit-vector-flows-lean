#!/usr/bin/env python3
"""Read-only verification of the proposed code-only PR166 merge tree.

This verifies exact sources and tree scope against prior successful hosted
evidence. It does not publish, invoke Lean, update statuses, or bypass a
required branch/check/approval gate.
"""

import argparse
import hashlib
import json
import re
import subprocess
from pathlib import Path


def sha(data):
    return hashlib.sha256(data).hexdigest()


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", type=Path, default=Path(__file__).resolve().parents[3])
    parser.add_argument("--base", required=True, help="Exact latest main commit containing the research publication")
    parser.add_argument("--candidate", required=True, help="Exact proposed two-parent code-only merge commit")
    parser.add_argument("--allowlist", type=Path, default=Path(__file__).with_name("code-only-reintegration-allowlist-round2.json"))
    parser.add_argument("--report", type=Path, help="Optional local JSON report path")
    args = parser.parse_args()
    repo = args.repo.resolve()

    def git(*parts):
        return subprocess.check_output(["git", *parts], cwd=repo)

    def contents(commit, path):
        return git("show", f"{commit}:{path}")

    allow = json.loads(args.allowlist.read_text())
    base = git("rev-parse", args.base + "^{commit}").decode().strip()
    candidate = git("rev-parse", args.candidate + "^{commit}").decode().strip()
    public = allow["public_source_parent"]
    parents = git("show", "-s", "--format=%P", candidate).decode().strip().split()
    assert len(parents) == 2 and set(parents) == {public, base}, ("unexpected merge parents", parents)
    for ancestor in (base, public):
        subprocess.check_call(["git", "merge-base", "--is-ancestor", ancestor, candidate], cwd=repo)

    changed = {}
    for line in git("diff", "--no-renames", "--name-status", base, candidate, "--").decode().splitlines():
        status, path = line.split("\t")
        changed[path] = status
    expected = {row["path"]: row for row in allow["allowed_files"]}
    assert len(expected) == allow["expected_diff_path_count"] == 10
    assert set(changed) == set(expected), {"unexpected": sorted(set(changed) - set(expected)), "missing": sorted(set(expected) - set(changed))}
    for path, row in expected.items():
        assert changed[path] == row["change"], (path, changed[path], row["change"])
        assert sha(contents(candidate, path)) == row["sha256"], ("changed reviewed bytes", path)

    manifest_path = "ci/lean/contributions/v2-simplification-308c.json"
    prior_manifest = json.loads(contents(public, manifest_path))
    new_manifest = json.loads(contents(candidate, manifest_path))
    old_meta = prior_manifest.pop("compilerAcceptance")
    new_meta = new_manifest.pop("compilerAcceptance")
    assert prior_manifest == new_manifest, "manifest changed beyond compilerAcceptance"
    assert isinstance(new_meta, str) and new_meta and new_meta != old_meta
    assert len(new_manifest["roots"]) == 8 and len(new_manifest["audits"]) == 1
    assert new_manifest["action"] == "v2-proof-reduction"

    reference_path = repo / allow["reference_source_cone"]
    reference_bytes = reference_path.read_bytes()
    assert sha(reference_bytes) == allow["reference_source_cone_sha256"], "reference evidence changed"
    reference = json.loads(reference_bytes)
    modules = {}
    pending = list(new_manifest["roots"] + new_manifest["audits"])
    while pending:
        module = pending.pop()
        if module in modules:
            continue
        data = contents(candidate, module.replace(".", "/") + ".lean")
        imports = []
        for line in data.decode().splitlines():
            match = re.match(r"^\s*(?:public\s+)?import\s+(?:all\s+)?([A-Za-z0-9_.]+)(.*)$", line)
            if match:
                tail = match.group(2).strip()
                assert not tail or tail.startswith("--"), ("unparsed import suffix", module, line)
                imports.append(match.group(1))
        modules[module] = {"sha256": sha(data), "imports": imports}
        pending.extend(dep for dep in imports if dep == "JainFirst" or dep.startswith("JainFirst."))
    assert len(modules) == allow["expected_project_source_closure_count"] == 159
    assert modules == reference["modules"], "project source/import closure differs from the checked cohort"
    for path, expected_sha in allow["configuration_sha256"].items():
        assert sha(contents(candidate, path)) == expected_sha, ("pinned configuration/checker changed", path)

    result = {
        "status": "pass",
        "scope": "read-only exact-tree, source-equivalence and manifest review; no compiler replay",
        "base": base, "candidate": candidate, "parents": parents,
        "allowlist_sha256": sha(args.allowlist.read_bytes()),
        "changed_files": changed,
        "owned_lean_files_byte_identical_to_successful_hosted_cohort": 9,
        "project_source_closure_identical_modules": len(modules),
        "configuration_and_common_checker_identical": True,
        "only_manifest_metadata_updated": True,
        "successful_ci_evidence": allow["successful_ci"],
        "compiler_replayed": False,
        "full_binary_checkpoint_independently_rehashed": False,
        "active_paper_blueprint_or_geometric_status_changed": False,
        "publication_gate": "Coordinator must still evaluate required branch, check and approval gates on this candidate; no such gate is bypassed by source equivalence.",
    }
    rendered = json.dumps(result, indent=2, ensure_ascii=False) + "\n"
    if args.report:
        args.report.parent.mkdir(parents=True, exist_ok=True)
        args.report.write_text(rendered)
    print(rendered, end="")


if __name__ == "__main__":
    main()
