#!/usr/bin/env python3
"""Materialize the independently reviewed five-action dependency revision.

No Lean, network request, Git index, commit, ref update, or push is performed.
The immutable request must be enabled and fully pinned before any write. The
unchanged builder and separately pinned full-page comparator both must pass.
"""
from __future__ import annotations

import argparse
from collections import Counter
import copy
import datetime
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import sys
import time

sys.dont_write_bytecode = True


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def regular(path):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size <= 64 * 1024**2,
         "Missing, linked or oversized control file")
    return path.read_bytes()


def execute(repo, command, log):
    environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", GIT_OPTIONAL_LOCKS="0",
                       GIT_NO_REPLACE_OBJECTS="1", GIT_NO_LAZY_FETCH="1")
    environment.pop("PYTHONPATH", None)
    started = datetime.datetime.now(datetime.timezone.utc).isoformat()
    tick = time.monotonic()
    with log.open("xb") as stream:
        result = subprocess.run(command, cwd=repo, env=environment,
                                stdout=stream, stderr=subprocess.STDOUT, timeout=600)
    return {"command": [str(x) for x in command], "exit_code": result.returncode,
            "started_utc": started, "elapsed_seconds": time.monotonic() - tick,
            "log_bytes": log.stat().st_size, "log_sha256": sha(regular(log))}


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--request", type=Path, required=True)
    parser.add_argument("--request-sha256", required=True)
    parser.add_argument("--output-dir", type=Path, required=True)
    args = parser.parse_args()
    repo, request_path, output = args.repository.resolve(), args.request.resolve(), args.output_dir.resolve()
    need(not output.exists() and not output.is_relative_to(repo), "Output must be new and outside checkout")
    request_raw = regular(request_path)
    need(re.fullmatch(r"[0-9a-f]{64}", args.request_sha256)
         and sha(request_raw) == args.request_sha256, "Request is not independently pinned")
    request = json.loads(request_raw, object_pairs_hook=unique)
    need(request.get("enabled") is True, "Publication request is disabled")
    comparator_row = request["metadata"]["complete_page_comparator"]
    comparator = repo / comparator_row["path"]
    need(comparator.resolve().is_relative_to(repo)
         and sha(regular(comparator)) == comparator_row["sha256"], "Comparator source pin differs")
    module_spec = importlib.util.spec_from_file_location("fredholm_publication_compare", comparator)
    need(module_spec is not None and module_spec.loader is not None, "Missing comparator module")
    review = importlib.util.module_from_spec(module_spec)
    module_spec.loader.exec_module(review)
    request, owned, inventory = review.admit_request(repo, request_path, args.request_sha256)
    metadata, accepted = request["metadata"], request["accepted"]
    self_path = Path(__file__).resolve()
    self_row = metadata["materializer"]
    need(self_path == repo / self_row["path"]
         and sha(regular(self_path)) == self_row["sha256"]
         and review.blob(regular(self_path)) == self_row["git_blob"], "Materializer source pin differs")
    head = review.git(repo, "rev-parse", "HEAD").decode().strip()
    need(head == request["expected_publication_branch_head"], "Publication seed head changed")
    need(review.git(repo, "rev-parse", "--show-toplevel").decode().strip() == str(repo), "Not the checkout root")
    need(not review.git(repo, "diff", "--no-ext-diff", "--name-only", "-z")
         and not review.git(repo, "diff", "--cached", "--no-ext-diff", "--name-only", "-z"),
         "Tracked checkout or index is already modified")
    base = request["publication_base_commit"]
    review.git(repo, "merge-base", "--is-ancestor", base, head)
    review.git(repo, "merge-base", "--is-ancestor", accepted["proof_source_commit"], head)
    originals = {}
    preimages = dict(metadata["metadata_preimage_sha256"], **metadata["frozen_preimage_sha256"])
    for name, expected in preimages.items():
        raw = review.read(repo, name)
        need(sha(raw) == expected and raw == review.git(repo, "show", base + ":" + name),
             "Metadata or frozen preimage differs: " + name)
        originals[name] = raw
    need(review.read(repo, "blueprint/build.py") == review.git(repo, "show", base + ":blueprint/build.py"),
         "Blueprint builder changed")
    approved = review.parse(review.checked_reference(repo, metadata["approved_target_delta"]))
    before = review.parse(originals[review.MILESTONES])
    target, original = approved["target"], review.nodes(before)[review.TARGET]
    need(review.node_digest(original) == metadata["target_before_reviewed_action_digest"],
         "Original reviewed target preimage differs")
    milestones = review.revised_actions(before, approved)
    catalogue = review.parse(originals[review.CATALOGUE])
    need(all(review.nodes(catalogue)[key] == review.nodes(before)[key] for key in review.REVISED_ACTIONS)
         and review.OWN_KEY not in catalogue["sourceEvidence"], "Catalogue precondition differs")
    catalogue = review.replace_revised_actions(catalogue, approved)
    catalogue = review.rebind_current_source_records(
        repo, catalogue, metadata["approved_existing_source_fingerprint_updates"], inventory, base)
    catalogue["sourceEvidence"][review.OWN_KEY] = copy.deepcopy(approved["catalogueEvidence"])
    audit = review.parse(originals[review.AUDIT])
    need(review.OWN_KEY not in audit, "Owned source evidence already exists")
    audit["activeContracts"] = review.revised_reviews(audit, milestones, approved, owned)
    additions, updates = metadata["approved_new_source_fingerprints"], metadata["approved_existing_source_fingerprint_updates"]
    need(not (set(additions) & set(audit["sourceSha256"]))
         and set(updates) <= review.CHANGED_EXISTING_SOURCES, "Unapproved fingerprint replacement")
    audit["sourceSha256"].update(additions)
    for name, row in updates.items():
        need(audit["sourceSha256"].get(name) == row["before"], "Existing source fingerprint preimage differs")
        audit["sourceSha256"][name] = row["after"]
    need(audit["activeNodeCount"] == 670 and audit["activeEdgeCount"] == 1620,
         "Original source-audit graph counts differ")
    audit["activeEdgeCount"] = len(review.edges(milestones))
    audit["statusCounts"] = dict(Counter(n["status"] for n in milestones["nodes"]))
    audit[review.OWN_KEY] = copy.deepcopy(approved["auditEvidence"])
    apis = review.load_blueprint_apis(repo, base, metadata)
    frozen = review.materialize_frozen_revision(
        apis, originals, before, milestones, metadata["structural_revision"])
    replacements = {review.MILESTONES: review.encoded(milestones),
                    review.CATALOGUE: review.encoded(catalogue), review.AUDIT: review.encoded(audit)}
    replacements.update(frozen)
    for row in metadata["approved_document_count_spans"]:
        name, prior, replacement = row["path"], row["before"].encode(), row["after"].encode()
        need(name in {"README.md", "blueprint/README.md", "leftover_plan.md"} and name not in replacements,
             "Unapproved or duplicate count-document path")
        raw = review.read(repo, name)
        need(raw == review.git(repo, "show", base + ":" + name) and raw.count(prior) == 1,
             "Count-document preimage changed")
        originals[name] = raw
        replacements[name] = raw.replace(prior, replacement, 1)
    need(set(metadata["exact_allowed_changed_paths"]) == review.CORE | set(approved["evidenceFiles"]) | (set(replacements) - review.CORE),
         "Exact changed-path inventory differs")
    output.mkdir(parents=True)
    def receipt(name, value):
        with (output / name).open("xb") as stream:
            stream.write(review.encoded(value))
    receipt("materialization-plan.json", {"schema": "relative-parameter-fredholm-materialization-plan-23c584/v1",
        "seed_head": head, "baseline": base, "request_sha256": args.request_sha256,
        "materializer_sha256": sha(regular(self_path)), "comparator_sha256": comparator_row["sha256"],
        "originals": {n: sha(v) for n, v in originals.items()}, "planned_metadata_paths": sorted(replacements),
        "mathematical_acceptance_granted": False, "remote_publication": False})
    for name, raw in replacements.items():
        need(review.read(repo, name) == originals[name], "Preimage changed before writing")
        (repo / name).write_bytes(raw)
    build = execute(repo, [sys.executable, "-B", "blueprint/build.py"], output / "blueprint-build.log")
    receipt("blueprint-build-receipt.json", build)
    need(build["exit_code"] == 0, "Unchanged blueprint builder failed")
    comparison = execute(repo, [sys.executable, "-B", str(comparator), "--repository", str(repo),
        "--request", str(request_path), "--request-sha256", args.request_sha256,
        "--output", str(output / "complete-render-review.json")], output / "comparison.log")
    receipt("comparison-receipt.json", comparison)
    need(comparison["exit_code"] == 0, "Separately pinned complete-page comparison failed")
    comparison_raw = regular(output / "complete-render-review.json")
    result = review.parse(comparison_raw)
    need(result["result"] == review.RESULT
         and result["request_sha256"] == args.request_sha256
         and result["comparison_source_sha256"] == comparator_row["sha256"], "Unexpected comparison receipt")
    paths = review.CORE | (set(replacements) - review.CORE)
    files = {name: {"sha256": sha(review.read(repo, name)), "git_blob": review.blob(review.read(repo, name)),
                    "bytes": len(review.read(repo, name))} for name in sorted(paths)}
    need(files[review.PAGE]["sha256"] == result["candidate_page_sha256"]
         and files[review.SVG]["sha256"] == result["candidate_svg_sha256"]
         and files[review.LAYOUT_AUDIT]["sha256"] == result["candidate_layout_audit_sha256"],
         "Compared outputs changed")
    need(sha(regular(self_path)) == self_row["sha256"]
         and sha(regular(comparator)) == comparator_row["sha256"]
         and sha(regular(request_path)) == args.request_sha256
         and review.git(repo, "rev-parse", "HEAD").decode().strip() == head, "Control source or seed changed")
    receipt("materialization-receipt.json", {"schema": "relative-parameter-fredholm-materialization-result-23c584/v1",
        "result": "passed", "seed_head": head, "baseline": base, "request_sha256": args.request_sha256,
        "builder": build, "comparison": comparison, "comparison_receipt_sha256": sha(comparison_raw),
        "files": files, "actual_generated_utc": result["actual_generated_utc"],
        "mathematical_acceptance_granted": False, "lean_execution": False,
        "git_index_commit_ref_or_push_mutation": False})
    print(json.dumps({"result": "materialized_and_compared", "files": len(files),
                      "receipt_sha256": sha(regular(output / "materialization-receipt.json"))}))


if __name__ == "__main__":
    main()
