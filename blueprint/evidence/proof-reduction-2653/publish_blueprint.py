#!/usr/bin/env python3
"""Generate exact, reviewed blueprint outputs on one isolated publication branch.

No archives, remote code, arbitrary commands, branch arguments or source patches
are accepted. The workflow is temporary and must be removed before the PR merges.
"""

import hashlib
import json
import os
import re
import subprocess
from pathlib import Path


REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/proof-reduction-current-20261210-2653"
BASELINE = "bb6957099011e07b7776e223e38c2c3403485c2c"
DIRECTORY = "blueprint/evidence/proof-reduction-2653/"
PLAN = DIRECTORY + "publication-plan.json"
MIGRATOR = DIRECTORY + "migrate_blueprint.py"
SPEC = DIRECTORY + "reduction-plan.json"
PATCHES = DIRECTORY + "math-patches.json"
PAPER_REFERENCES = DIRECTORY + "paper-reference-update.json"
SELF = DIRECTORY + "publish_blueprint.py"
OUTPUTS = {
    "blueprint/milestones.json",
    "blueprint/atomic/catalogue.json",
    "blueprint/atomic/decisions.json",
    "blueprint/atomic/manifest.json",
    "blueprint/atomic/history/v2-obligation-reduction-2653-before.json",
    "blueprint/evidence/complete-source-audit.json",
    "blueprint/evidence/v2-obligation-reduction-2653-migration.json",
    "blueprint/frozen.json",
    "blueprint/frozen.lock.json",
    "blueprint/frozen_layout.json",
    "blueprint/layout_areas.json",
    "blueprint/math-references.json",
    "blueprint/index.html",
    "blueprint/dependency_graph.svg",
    "blueprint/archived.html",
    "blueprint/bundled.html",
}
REQUIRED_INPUTS = {
    SELF, MIGRATOR, SPEC, PATCHES, PAPER_REFERENCES,
    "blueprint/build.py", "blueprint/template.html",
    "blueprint/organized_layout.py", "blueprint/archive_template.html",
    "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex",
    "paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf",
}
ROOT = Path.cwd().resolve()


def need(condition, message):
    if not condition:
        raise RuntimeError(message)


def path(name):
    p = (ROOT / name).resolve()
    need(p.is_relative_to(ROOT) and not Path(name).is_absolute(),
         "Publication path is outside repository: " + name)
    need(p.is_file() and not (ROOT / name).is_symlink(),
         "Expected a regular repository file: " + name)
    return p


def sha256(name):
    return hashlib.sha256(path(name).read_bytes()).hexdigest()


def verify_hashes(entries):
    for name, expected in entries.items():
        need(re.fullmatch(r"[0-9a-f]{64}", expected) is not None,
             "Malformed reviewed hash: " + name)
        need(sha256(name) == expected, "Reviewed hash mismatch: " + name)


def run(*args):
    return subprocess.check_output(args, cwd=ROOT).decode().strip()


def changed_paths():
    tracked = run("git", "diff", "--name-only", "-z", "HEAD", "--")
    untracked = run("git", "ls-files", "--others", "--exclude-standard", "-z")
    return {p for text in (tracked, untracked) for p in text.split("\0") if p}


def main():
    activation = os.environ["GITHUB_SHA"]
    need(re.fullmatch(r"[0-9a-f]{40}", activation) is not None, "Invalid triggering commit")
    need(os.environ.get("GITHUB_EVENT_NAME") == "push", "Only the exact branch push may publish")
    need(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY, "Wrong repository")
    need(os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH, "Wrong publication branch")
    need(run("git", "rev-parse", "HEAD") == activation, "Checkout is not the triggering commit")
    need(not changed_paths(), "Activation checkout is dirty")
    expected_plan = os.environ["PUBLICATION_PLAN_SHA256"]
    verify_hashes({PLAN: expected_plan})
    plan = json.loads(path(PLAN).read_text())
    need(plan["schema"] == 1 and plan["baseline"] == BASELINE, "Wrong reviewed baseline")
    need(plan["repository"] == REPOSITORY and plan["branch"] == BRANCH, "Wrong publication destination")
    need(set(plan["outputSha256"]) == OUTPUTS, "Output manifest is not the fixed whitelist")
    need(REQUIRED_INPUTS <= set(plan["inputSha256"]), "Missing reviewed control/source inputs")
    need(not (set(plan["inputSha256"]) & OUTPUTS), "Input hashes cannot excuse generated outputs")
    verify_hashes(plan["inputSha256"])
    spec = json.loads(path(SPEC).read_text())
    mathematical_patch = json.loads(path(PATCHES).read_text())
    need(set(mathematical_patch["reviewBasis"]) <= set(plan["inputSha256"]),
         "An independently reviewed basis record lacks a pinned input hash")
    need(spec["baseline"] == BASELINE, "Migrator specification uses a different baseline")
    need(spec["reviewedTargetCounts"] == plan["targetCounts"], "Target counts disagree")

    # Fetch only the reviewed commit if a multi-commit activation is shallow.
    exists = subprocess.run(["git", "cat-file", "-e", BASELINE + "^{commit}"],
                            cwd=ROOT, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
    if exists.returncode:
        subprocess.run(["git", "fetch", "--no-tags", "--depth=1", "origin", BASELINE],
                       cwd=ROOT, check=True)

    subprocess.run(["python3", MIGRATOR, "--repo", ".", "--spec", SPEC,
                    "--patches", PATCHES, "--write"], cwd=ROOT, check=True)

    # Reapply the independently reviewed page/search metadata, not any new claims.
    refs_path = path("blueprint/math-references.json")
    refs = json.loads(refs_path.read_text())
    paper = json.loads(path(PAPER_REFERENCES).read_text())
    need(set(paper["sources"]) == {"manuscript"}, "Unexpected paper-source patch")
    need(set(paper["sources"]["manuscript"]) <= {"pages", "sha256", "texSha256"},
         "Unexpected manuscript metadata field")
    refs["sources"]["manuscript"].update(paper["sources"]["manuscript"])
    refs["sources"]["manuscript"]["edition"] = plan["manuscriptEdition"]
    for key, fields in paper["references"].items():
        need(key in refs["references"] and set(fields) <= {"page", "endPage", "search"},
             "Unexpected paper reference patch: " + key)
        refs["references"][key].update(fields)
    refs_path.write_text(json.dumps(refs, ensure_ascii=False, indent=2) + "\n")

    subprocess.run(["python3", "blueprint/build.py"], cwd=ROOT, check=True)
    # The unchanged builder stamps one volatile generation time into index.html.
    # Keep the independently reviewed local render's timestamp and then compare
    # the entire file byte-for-byte by SHA-256. No proof/graph field is rewritten.
    reviewed_time = plan["reviewedGeneratedAt"]
    need(re.fullmatch(r"[0-9]{4}-[0-9]{2}-[0-9]{2}T[0-9]{2}:[0-9]{2}:[0-9]{2}(?:\.[0-9]{1,6})?\+00:00",
                      reviewed_time) is not None, "Malformed reviewed generation timestamp")
    index_path = path("blueprint/index.html")
    page = index_path.read_text()
    pattern = r'"generated": "[^"\r\n]*"'
    matches = re.findall(pattern, page)
    need(len(matches) == 1, "Expected exactly one volatile generation timestamp")
    replacement = '"generated": ' + json.dumps(reviewed_time)
    page, replacements = re.subn(pattern, lambda _: replacement, page)
    need(replacements == 1, "Timestamp normalization was not unique")
    index_path.write_text(page)
    print(json.dumps({"generatedTimestampNormalization": {
        "hosted": matches[0], "reviewedLocal": reviewed_time, "replacements": replacements}}))
    verify_hashes(plan["inputSha256"])
    verify_hashes(plan["outputSha256"])
    changed = changed_paths()
    need(changed and changed <= OUTPUTS, "Generator changed an unexpected path: " + repr(changed - OUTPUTS))
    subprocess.run(["git", "diff", "--check"], cwd=ROOT, check=True)
    need(run("git", "rev-parse", "HEAD") == activation, "Activation commit moved while generating")

    ref = "refs/heads/" + BRANCH
    remote = run("git", "ls-remote", "--exit-code", "origin", ref).split()
    need(remote == [activation, ref], "Publication branch moved; refusing to overwrite it")
    subprocess.run(["git", "add", "--", *sorted(OUTPUTS)], cwd=ROOT, check=True)
    subprocess.run(["git", "-c", "user.name=github-actions[bot]",
                    "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com",
                    "commit", "-m", "Publish reviewed disc parameter-limit reduction and paper references"],
                   cwd=ROOT, check=True)
    need(run("git", "rev-parse", "HEAD^") == activation, "Publication commit is not the exact activation child")
    subprocess.run(["git", "push", "origin", "HEAD:" + ref], cwd=ROOT, check=True)
    print(json.dumps({"publishedCommit": run("git", "rev-parse", "HEAD"),
                      "branch": BRANCH, "baseline": BASELINE,
                      "targetCounts": plan["targetCounts"], "verifiedFiles": len(OUTPUTS)}, indent=2))


if __name__ == "__main__":
    main()
