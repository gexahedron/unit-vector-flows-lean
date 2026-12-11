#!/usr/bin/env python3
"""Generate exact, reviewed blueprint outputs on one isolated publication branch.

No archives, remote code, arbitrary commands, branch arguments or source patches
are accepted. The workflow is temporary and must be removed before the PR merges.
"""

from collections import Counter
import hashlib
import json
import os
import re
import subprocess
from pathlib import Path


REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/proof-reduction-integration-20261210-2653"
REVIEWED_PR_HEAD = "5e92d71752b7b4e128fc378b41a4bde5fdfb9549"
PEER_HEAD = "7dc2df90075fd297673899d85bc28714c3cb6067"
TARGET_COUNTS = {"nodes": 770, "proved": 616, "open": 144, "conditional": 10}
TARGET_EDGES = 2110
DIRECTORY = "blueprint/evidence/proof-reduction-2653/"
PLAN = DIRECTORY + "final-integration-plan.json"
INTEGRATOR = DIRECTORY + "integrate_peer_status.py"
INDEPENDENT_REVIEW = DIRECTORY + "independent-final-integration-review.json"
SELF = DIRECTORY + "publish_final_integration.py"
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
    SELF, INTEGRATOR, INDEPENDENT_REVIEW,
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
    need(plan["schema"] == 1, "Unexpected publication-plan schema")
    need(plan["reviewedPrHead"] == REVIEWED_PR_HEAD and plan["peerHead"] == PEER_HEAD,
         "The publication plan does not bind both reviewed snapshots")
    need(plan["targetCounts"] == TARGET_COUNTS and plan["targetEdges"] == TARGET_EDGES,
         "The publication plan does not have the reviewed integrated counts")
    need(plan["repository"] == REPOSITORY and plan["branch"] == BRANCH, "Wrong publication destination")
    need(set(plan["outputSha256"]) == OUTPUTS, "Output manifest is not the fixed whitelist")
    need(REQUIRED_INPUTS <= set(plan["inputSha256"]), "Missing reviewed control/source inputs")
    need(not (set(plan["inputSha256"]) & OUTPUTS), "Input hashes cannot excuse generated outputs")
    verify_hashes(plan["inputSha256"])
    # The activation is a dedicated merge child of both immutable reviewed heads.
    # This verifies the two actual Git parents, not merely an ancestry assertion.
    headers = run("git", "cat-file", "-p", activation).split("\n\n", 1)[0].splitlines()
    parents = [line.removeprefix("parent ") for line in headers if line.startswith("parent ")]
    need(parents == [REVIEWED_PR_HEAD, PEER_HEAD], "Activation parents are not the two reviewed snapshots")
    for snapshot in (REVIEWED_PR_HEAD, PEER_HEAD):
        exists = subprocess.run(["git", "cat-file", "-e", snapshot + "^{commit}"],
                                cwd=ROOT, stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL)
        if exists.returncode:
            subprocess.run(["git", "fetch", "--no-tags", "--depth=1", "origin", snapshot],
                           cwd=ROOT, check=True)

    # This exact, independently reviewed integrator reads both original snapshots
    # and copies the accepted peer node, catalogue and source-audit records. It
    # does not rerun the earlier retirement or paper-reference migration.
    subprocess.run(["python3", INTEGRATOR], cwd=ROOT, check=True)

    subprocess.run(["python3", "blueprint/build.py"], cwd=ROOT, check=True)
    nodes = json.loads(path("blueprint/milestones.json").read_text())["nodes"]
    counts = {"nodes": len(nodes), **dict(Counter(node["status"] for node in nodes))}
    edges = sum(len(node["needs"]) for node in nodes)
    need(counts == TARGET_COUNTS and edges == TARGET_EDGES,
         "Actual integrated blueprint counts differ from the reviewed candidate")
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
                    "commit", "-m", "Integrate accepted moving-track labels without reverting the disc reduction"],
                   cwd=ROOT, check=True)
    need(run("git", "rev-parse", "HEAD^") == activation, "Publication commit is not the exact activation child")
    subprocess.run(["git", "push", "origin", "HEAD:" + ref], cwd=ROOT, check=True)
    print(json.dumps({"publishedCommit": run("git", "rev-parse", "HEAD"),
                      "branch": BRANCH, "reviewedPrHead": REVIEWED_PR_HEAD, "peerHead": PEER_HEAD,
                      "targetCounts": counts, "targetEdges": edges, "verifiedFiles": len(OUTPUTS)}, indent=2))


if __name__ == "__main__":
    main()
