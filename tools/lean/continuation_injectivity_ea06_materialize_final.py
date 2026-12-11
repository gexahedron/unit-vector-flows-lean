#!/usr/bin/env python3
"""Materialize the accepted ea06 target delta on the pinned current blueprint.

This local controller runs the unchanged blueprint builder and an independently
pinned complete-page comparator. It does not run Lean or perform network, Git
index, commit, reference, or push operations. The outer publication job owns its
independent evidence recovery and ordinary branch-head lease.
"""
from __future__ import annotations

import argparse
from collections import Counter
import copy
import datetime
import gzip
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import time

BASELINE = "9be8d8d1fdd271c2bebccd57bb9890de8c01b5ec"
BLUEPRINT_TREE = "a1e545c4f80eb74580b91b370fd9194ecf1659c3"
INTEGRATION = "c9f1c578c4d0b070b8a3ee832d4df7685db03abd"
INTEGRATION_TREE = "df3c11d24fafbdeba8c8319c9d63e36eeb70739f"
PROOF = "464dd537240853d278e3bb76c383ebbff0ecc14e"
TARGET = "continuation-maps--breaking-injectivity"
OWN_KEY = "continuationInjectivityEa06"
APPROVED_SHA = "12c84557e50813dcf20903a3bedc05e6c6730ea511a182f84f41cc35727d23d4"
COMPARATOR_SHA = "890bcf71b23a2fb5644c733fd853180a09cd1a24bf168af24da21a839b3b772a"
BUILDER_SHA = "fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3"
ORIGINAL_NODE_SHA = "3f633d823754d9264ac91f4702e0b83522634e514f43b3d04d8ab0d59e3842c1"
EVIDENCE = "docs/validation/continuation-injectivity-ea06/hosted-48474703915-attempt-2/"
ACCEPTANCE = EVIDENCE + "original-contract-acceptance.md"
ACCEPTANCE_SHA = "50ae7a4334787477a8fec3422bf2f2ac183ab1bdc55460c20d9bb214882902f1"
REPORT = EVIDENCE + "verification-v6-report.json.gz"
REPORT_BYTES = 12155127
REPORT_SHA = "856445513c4db0b24b010eee6ef5734c385126fa270cfafc0dde693692509b71"
CONDITIONS = ["continuation-maps--breaking-coherent-corrections",
              "continuation-maps--breaking-phase-slice"]
NEEDS = CONDITIONS + ["continuation-maps--breaking-smooth-recovery",
                      "continuation-maps--breaking-physical-jets"]
MILESTONES = "blueprint/milestones.json"
CATALOGUE = "blueprint/atomic/catalogue.json"
AUDIT = "blueprint/evidence/complete-source-audit.json"
SVG = "blueprint/dependency_graph.svg"
PAGE = "blueprint/index.html"

# These seven byte projections were derived before publication from the exact
# current-main preimages and the separately reviewed unchanged approved delta.
# The actual HTML is checked in full by the pinned comparator, preserving the
# unchanged builder's real UTC timestamp. No old page-byte identity is claimed.
STATIC = {
    MILESTONES: (
        "47b5742d464ea8e9c49d048f1bd3688333e4213757728c83bb381d92eca952c8",
        "31031a4468466dd6fdc5d2254649a43915cd4b9f95aa1dc1a0535db0e51997d7",
        "04ce26903f6b445870144fe4f937e393e23250bd"),
    CATALOGUE: (
        "c0c65c9ae972a485691b5211efde84caa63323d6ad8926abb0ab79f2355e1be2",
        "cf8bb7d2b5fb6d34546a2d7047dfc60e737fcee513fcbbfa07419abdde9e80eb",
        "fcebca6bc9303772bf7900f5e96fdcdb67a8f6af"),
    AUDIT: (
        "a93401e59571b3602d1e46de626c887ca3142eb1c826f1f04deeac0c56c826b5",
        "c7014cddb9dc76f7f424cfc034f6d0a4fe9326d15fb3e86f64861122d51175b2",
        "815b7e81060a5a1b2ea79e580cae44e7e890cbbf"),
    SVG: (
        "cc54244715b461d7a59c8da39744e74971f4d9584b174283d584bd11674f1e6f",
        "a80f0db310bbbb82b9eb61d6bd9d189026ff748c5d86c548c6f9ca4a14786249",
        "60f1045e72c9af3b63836b5b5c6a801f52473040"),
    "README.md": (
        "c4bd54fcec880e86757253637fd9d608ce4517cb51543089f516bab2b0eb2cf8",
        "d2edafbae11d3b4849c83767d90fa5dfe03ee1a450a2ed866959f589642545c0",
        "3d70d3c523903848f31a3e9ce6ba000bee3f8573"),
    "blueprint/README.md": (
        "61dab280e64d5207d6cf946e3f15bdcf196f3c2cc710f39d1c3fce9e22631007",
        "3ae4fefac97f7cc416800f09fa2db61163065f466db3f2cf18f044b0f51d7519",
        "fdc3fd1111a8f4c3541cc8f5d98cc268a80a0e6b"),
    "leftover_plan.md": (
        "45e062ce369c4fe4c95de42f70b6c8db44fba9571b45240e89afe613f7811b8c",
        "1b2c3ca3e561ff5cfa16fbe1aa86272861c39b946e9d5ab65f69785f88b9a86c",
        "a77089a439ae318951bde1b8f68d49e4105ec5fe"),
}
DOC_SPANS = {
    "README.md": "751 actions and 2008 arrows: 610 Formalized, 132 Open and 9 Conditional",
    "blueprint/README.md": "751 actions and 2008 arrows: 610 Formalized, 131 Open and 10 Conditional",
    "leftover_plan.md": "761 actions and 2038 arrows: 618 Formalized, 134 Open and 9 Conditional",
}
NEW_DOC_SPAN = "751 actions and 2008 arrows: 610 Formalized, 130 Open and 11 Conditional"
ALLOWED = set(STATIC) | {PAGE}
GIT_ENV = dict(os.environ, GIT_OPTIONAL_LOCKS="0", GIT_NO_REPLACE_OBJECTS="1",
               GIT_NO_LAZY_FETCH="1")


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def oid(raw):
    return hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key: " + key)
        result[key] = value
    return result


def parse(raw):
    return json.loads(raw, object_pairs_hook=unique_object)


def encoded(value):
    return (json.dumps(value, indent=2, ensure_ascii=False) + "\n").encode()


def git(repo, *args):
    return subprocess.check_output(
        ["git", "--no-replace-objects", "-C", str(repo), *args],
        env=GIT_ENV, stderr=subprocess.PIPE)


def regular(path, limit=32 * 1024 * 1024):
    require(path.is_file() and not path.is_symlink(), "Nonregular file: " + str(path))
    require(path.stat().st_size <= limit, "File exceeds bounded admission: " + str(path))
    return path.read_bytes()


def read(repo, name):
    p = PurePosixPath(name)
    require(not p.is_absolute() and ".." not in p.parts and str(p) == name,
            "Noncanonical relative path")
    path = repo / name
    require(path.resolve().is_relative_to(repo), "Path leaves checkout: " + name)
    return regular(path)


def node_hash(node):
    omitted = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    raw = json.dumps({k: v for k, v in node.items() if k not in omitted},
                     sort_keys=True, ensure_ascii=False).encode()
    return sha(raw)


def target_index(document):
    indexes = [i for i, n in enumerate(document["nodes"]) if n["id"] == TARGET]
    require(len(indexes) == 1, "Target is missing or duplicated")
    return indexes[0]


def write_new(path, value):
    with path.open("xb") as f:
        f.write(encoded(value))


def command(repo, args, log):
    environment = dict(GIT_ENV, PYTHONDONTWRITEBYTECODE="1")
    environment.pop("PYTHONPATH", None)
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    tick = time.monotonic()
    with log.open("xb") as stream:
        result = subprocess.run(args, cwd=repo, env=environment, stdout=stream,
                                stderr=subprocess.STDOUT, timeout=600)
    return {"command": [str(x) for x in args], "exit_code": result.returncode,
            "started_utc": started, "elapsed_seconds": time.monotonic() - tick,
            "log_sha256": sha(regular(log)), "log_bytes": log.stat().st_size}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", required=True, type=Path)
    parser.add_argument("--approved-delta", required=True, type=Path)
    parser.add_argument("--comparator", required=True, type=Path)
    parser.add_argument("--output-dir", required=True, type=Path)
    args = parser.parse_args()
    repo = args.repository.resolve()
    output = args.output_dir.resolve()
    approved_path = args.approved_delta.resolve()
    comparator = args.comparator.resolve()
    script = Path(__file__).resolve()
    require(not output.exists() and not output.is_relative_to(repo),
            "Output directory must be new and outside the checkout")
    self_sha = sha(regular(script))
    require(sha(regular(approved_path)) == APPROVED_SHA, "Wrong approved metadata delta")
    require(sha(regular(comparator)) == COMPARATOR_SHA, "Wrong independent comparator")
    approved = parse(regular(approved_path))
    require(set(approved) == {"target", "targetReview", "catalogueEvidence",
                              "auditEvidence", "evidenceFiles"}, "Wrong delta schema")
    require(approved["evidenceFiles"] == {}, "Unexpected extra metadata files")
    require(git(repo, "rev-parse", "--show-toplevel").decode().strip() == str(repo),
            "Repository is not the checkout root")
    head = git(repo, "rev-parse", "HEAD").decode().strip()
    require(re.fullmatch(r"[0-9a-f]{40}", head), "Invalid HEAD")
    require(git(repo, "rev-parse", INTEGRATION + "^{tree}").decode().strip()
            == INTEGRATION_TREE, "Wrong reviewed integration tree")
    git(repo, "merge-base", "--is-ancestor", INTEGRATION, head)
    git(repo, "merge-base", "--is-ancestor", BASELINE, head)
    require(git(repo, "rev-parse", head + ":blueprint").decode().strip()
            == BLUEPRINT_TREE, "Blueprint drift since current-main admission")
    require(not git(repo, "diff", "--no-ext-diff", "--name-only", "-z")
            and not git(repo, "diff", "--cached", "--no-ext-diff", "--name-only", "-z"),
            "Tracked checkout or index is already modified")
    for name in ALLOWED:
        require(stat.S_IMODE((repo / name).stat().st_mode) == 0o644,
                "Unexpected original output mode: " + name)
        require(read(repo, name) == git(repo, "show", BASELINE + ":" + name),
                "Output preimage differs from current main: " + name)
    originals = {name: read(repo, name) for name in ALLOWED}
    for name, (before, _, _) in STATIC.items():
        require(sha(originals[name]) == before, "Wrong static preimage: " + name)
    require(sha(read(repo, "blueprint/build.py")) == BUILDER_SHA,
            "Unchanged builder source does not match")
    require(read(repo, "blueprint/build.py") == git(repo, "show", BASELINE + ":blueprint/build.py"),
            "Builder differs from current main")
    require(sha(read(repo, ACCEPTANCE)) == ACCEPTANCE_SHA, "Wrong semantic acceptance note")
    report_gzip = read(repo, REPORT)
    require(len(report_gzip) <= 16 * 1024 * 1024, "Report gzip exceeds bound")
    with gzip.open(repo / REPORT, "rb") as f:
        report_raw = f.read(REPORT_BYTES + 1)
        require(len(report_raw) == REPORT_BYTES and not f.read(1)
                and sha(report_raw) == REPORT_SHA, "Incomplete or changed verifier report")
    report_gzip_sha = sha(report_gzip)
    del report_raw, report_gzip

    own = {r["path"]: r["sourceSha256"] for r in approved["auditEvidence"]["records"]}
    require(len(own) == 13 and all(n.startswith(
        "JainFirst/Unconditional/ContinuationInjectivity/") and n.endswith(".lean")
        for n in own), "Wrong owned source inventory")
    for name, expected in own.items():
        require(sha(read(repo, name)) == expected
                and sha(git(repo, "show", PROOF + ":" + name)) == expected,
                "Owned proof bytes changed: " + name)
    target = approved["target"]
    milestones = parse(originals[MILESTONES])
    original = milestones["nodes"][target_index(milestones)]
    require(node_hash(original) == ORIGINAL_NODE_SHA and original["needs"] == NEEDS,
            "Original target contract changed")
    require(target["status"] == "conditional" and target["needs"] == NEEDS
            and [v["node"] for v in target["conditionalOn"]] == CONDITIONS,
            "Wrong target status or conditional scope")
    preserved = set(original) - {"status", "files", "evidence"}
    require({n: original[n] for n in preserved} == {n: target[n] for n in preserved},
            "Target statement, assumptions or selected data changed")
    before_counts = dict(Counter(n["status"] for n in milestones["nodes"]))
    require(before_counts == {"proved": 610, "open": 131, "conditional": 10}
            and len(milestones["nodes"]) == 751
            and sum(len(n["needs"]) for n in milestones["nodes"]) == 2008,
            "Current graph count changed")
    milestones["nodes"][target_index(milestones)] = copy.deepcopy(target)
    counts = dict(Counter(n["status"] for n in milestones["nodes"]))
    require(counts == {"proved": 610, "open": 130, "conditional": 11}, "Wrong new counts")
    catalogue = parse(originals[CATALOGUE])
    require(catalogue["nodes"][target_index(catalogue)] == original
            and OWN_KEY not in catalogue["sourceEvidence"], "Catalogue precondition failed")
    catalogue["nodes"][target_index(catalogue)] = copy.deepcopy(target)
    catalogue["sourceEvidence"][OWN_KEY] = approved["catalogueEvidence"]
    audit = parse(originals[AUDIT])
    require(OWN_KEY not in audit and len(audit["sourceSha256"]) == 3165
            and not (set(own) & set(audit["sourceSha256"])), "Source-audit precondition failed")
    audit["activeContracts"][TARGET] = approved["targetReview"]
    audit["sourceSha256"].update(own)
    audit["statusCounts"] = counts
    audit[OWN_KEY] = approved["auditEvidence"]
    replacements = {MILESTONES: encoded(milestones), CATALOGUE: encoded(catalogue),
                    AUDIT: encoded(audit)}
    for name, old in DOC_SPANS.items():
        needle = ("The active blueprint has **" + old + "**").encode()
        require(originals[name].count(needle) == 1, "Active count span is not unique: " + name)
        replacements[name] = originals[name].replace(
            needle, ("The active blueprint has **" + NEW_DOC_SPAN + "**").encode(), 1)
    for name, raw in replacements.items():
        require(sha(raw) == STATIC[name][1] and oid(raw) == STATIC[name][2],
                "Planned static replacement does not match reviewed bytes: " + name)

    output.mkdir(parents=True)
    before_hashes = {name: sha(raw) for name, raw in originals.items()}
    write_new(output / "materialization-plan.json", {
        "schema": "ea06-current-main-materialization-plan/v1", "head": head,
        "baseline": BASELINE, "integration": INTEGRATION, "script_sha256": self_sha,
        "approved_delta_sha256": APPROVED_SHA, "comparator_sha256": COMPARATOR_SHA,
        "before": before_hashes, "allowed_tracked_paths": sorted(ALLOWED),
        "static_outputs": {n: {"sha256": v[1], "git_blob": v[2]} for n, v in STATIC.items()},
        "actual_builder_timestamp_policy": "Preserved without normalization.",
        "proof_execution": False, "publication_performed": False})
    for name, raw in replacements.items():
        require(read(repo, name) == originals[name], "Preimage changed before writing: " + name)
        (repo / name).write_bytes(raw)
    build = command(repo, [sys.executable, "blueprint/build.py"], output / "blueprint-build.log")
    write_new(output / "blueprint-build-receipt.json", build)
    require(build["exit_code"] == 0, "Unchanged blueprint builder failed")
    after = {name: read(repo, name) for name in ALLOWED}
    for name, (_, expected_sha, expected_oid) in STATIC.items():
        require(sha(after[name]) == expected_sha and oid(after[name]) == expected_oid,
                "Actual static output differs from reviewed projection: " + name)
    changes = set(git(repo, "diff", "HEAD", "--no-ext-diff", "--name-only", "-z").decode().split("\0")) - {""}
    require(changes == ALLOWED, "Actual tracked change scope is not the exact eight files")
    require(not git(repo, "diff", "--cached", "--no-ext-diff", "--name-only", "-z"),
            "Index changed during materialization")
    compare = command(repo, [sys.executable, str(comparator), "--repository", str(repo),
        "--git-objects", str(repo), "--approved-delta", str(approved_path),
        "--output", str(output / "final-target-render-review.json")], output / "comparison.log")
    require(compare["exit_code"] == 0, "Independent full-page comparator failed")
    review_raw = regular(output / "final-target-render-review.json")
    review = parse(review_raw)
    require(review["result"] == "accepted_target_only_metadata_and_complete_rendered_delta"
            and review["comparison_source_sha256"] == COMPARATOR_SHA
            and review["candidate_page_sha256"] == sha(after[PAGE])
            and review["candidate_svg_sha256"] == STATIC[SVG][1], "Unexpected comparison receipt")
    page = after[PAGE].decode("utf-8")
    require(page.count("const data = ") == 1, "Generated page payload not unique")
    payload, _ = json.JSONDecoder(object_pairs_hook=unique_object).raw_decode(
        page.split("const data = ", 1)[1])
    generated = payload["meta"]["generated"]
    require(datetime.datetime.fromisoformat(generated).utcoffset() == datetime.timedelta(0),
            "Builder timestamp is not explicit UTC")
    for name, raw in after.items():
        require(read(repo, name) == raw and stat.S_IMODE((repo / name).stat().st_mode) == 0o644,
                "Output bytes or mode changed after comparison: " + name)
    require(git(repo, "rev-parse", "HEAD").decode().strip() == head, "Checkout HEAD drifted")
    require(sha(regular(script)) == self_sha and sha(regular(approved_path)) == APPROVED_SHA
            and sha(regular(comparator)) == COMPARATOR_SHA
            and sha(read(repo, "blueprint/build.py")) == BUILDER_SHA
            and sha(read(repo, ACCEPTANCE)) == ACCEPTANCE_SHA
            and sha(read(repo, REPORT)) == report_gzip_sha,
            "Controller, acceptance or recovered evidence changed")
    final_changes = set(git(repo, "diff", "HEAD", "--no-ext-diff", "--name-only", "-z").decode().split("\0")) - {""}
    require(final_changes == ALLOWED and not git(repo, "diff", "--cached", "--no-ext-diff", "--name-only", "-z"),
            "Tracked source/control scope or index changed after comparison")
    record = {
        "schema": "ea06-current-main-materialization-result/v1", "result": "passed",
        "head": head, "baseline": BASELINE, "baseline_blueprint_tree": BLUEPRINT_TREE,
        "integration": INTEGRATION, "proof": PROOF, "script_sha256": self_sha,
        "approved_delta_sha256": APPROVED_SHA, "comparator_sha256": COMPARATOR_SHA,
        "builder_sha256": BUILDER_SHA, "builder": build, "comparison": compare,
        "comparison_receipt_sha256": sha(review_raw), "actual_generated_utc": generated,
        "generated_timestamp_modified": False, "historical_page_reproduction_claimed": False,
        "nodes": 751, "arrows": 2008, "status_counts_before": before_counts,
        "status_counts_after": counts, "conditionalOn": CONDITIONS, "needs": NEEDS,
        "report": {"path": REPORT, "uncompressed_bytes": REPORT_BYTES,
                   "uncompressed_sha256": REPORT_SHA, "actual_gzip_sha256": report_gzip_sha},
        "files": {name: {"mode": "100644", "bytes": len(raw), "sha256": sha(raw),
                           "git_blob": oid(raw), "before_sha256": before_hashes[name]}
                  for name, raw in sorted(after.items())},
        "other_tracked_changes": [], "lean_execution": False,
        "git_index_commit_ref_or_push_mutation": False,
        "mathematical_acceptance": "Uses the separately accepted exact proof and original-contract review; this controller grants no new mathematical result.",
    }
    write_new(output / "materialization-receipt.json", record)
    print(json.dumps({"result": "passed", "files": len(after),
        "page_sha256": sha(after[PAGE]), "generated_utc": generated,
        "receipt_sha256": sha(regular(output / "materialization-receipt.json"))}))


if __name__ == "__main__":
    main()
