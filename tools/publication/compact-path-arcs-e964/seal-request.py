#!/usr/bin/env python3
"""Read an accepted local candidate and seal only its small publisher inputs.

This never mutates the candidate checkout or invokes a builder/compiler.
Run only after root accepts the independent publication-comparison report.
"""
import argparse
import base64
import gzip
import importlib.util
import json
from pathlib import Path
import shutil
import subprocess


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--review", required=True, type=Path)
    parser.add_argument("--inputs", required=True, type=Path)
    parser.add_argument("--payload-root", required=True, type=Path)
    args = parser.parse_args()
    repo, inputs, payload = args.repo.resolve(), args.inputs.resolve(), args.payload_root.resolve()
    helper = payload / "tools/publication/compact-path-arcs-e964/publish.py"
    spec = importlib.util.spec_from_file_location("arc_metadata_publisher", helper)
    module = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(module)
    home, need, git, record = helper.parent, module.need, module.git, module.record
    need(not payload.is_relative_to(repo) and not (home / "request.json").exists(),
         "Use a fresh external payload destination")
    need(module.textgit(repo, "rev-parse", "HEAD") == module.BASE,
         "Candidate must be at the exact reviewed proof-merge base")
    review_raw = args.review.read_bytes()
    review = json.loads(review_raw)
    need(review["status"] == "verified" and review["baseline_commit"] == module.BASE
         and review["reviewer_script_sha256"] == module.PINNED["review-compact-path-arcs-integration.py"],
         "Independent local publication review identity differs")
    for name, digest in review["reviewed_input_sha256"].items():
        need(module.sha(module.safe_path(repo, name).read_bytes()) == digest,
             "Candidate changed after independent comparison: " + name)
    paths = module.changed_paths(repo)
    need(paths == set(review["publication_changed_paths"]) and all(module.allowed(p) for p in paths),
         "Candidate scope differs from the accepted comparison")
    need(module.CORE <= paths, "Expected the complete eight metadata/count outputs")
    staging = home / "inputs"
    staging.mkdir(parents=True, exist_ok=True)
    for name, digest in module.PINNED.items():
        source = inputs / name
        need(source.is_file() and module.sha(source.read_bytes()) == digest,
             "Fixed reviewed tool/input is absent or changed: " + name)
        shutil.copyfile(source, staging / name)
    assembly = json.loads((staging / "compact-path-arcs-metadata-assembly-spec.json").read_bytes())
    document_paths = set()
    for row in assembly["document_replacements"]:
        source = inputs / row["input_file"]
        raw = source.read_bytes()
        need(len(raw) == row["bytes"] and module.sha(raw) == row["sha256"],
             "Final reviewed document input differs")
        dest = module.safe_path(staging, row["input_file"])
        dest.parent.mkdir(parents=True, exist_ok=True)
        dest.write_bytes(raw)
        document_paths.add(row["path"])
    overlays, small = {}, {}
    for name in sorted(paths - module.CORE - document_paths):
        raw = module.safe_path(repo, name).read_bytes()
        source_name = module.EVIDENCE_SOURCE_MAP.get(name, name)
        found = subprocess.run(["git", "-C", str(repo), "show", module.EVIDENCE + ":" + source_name],
                               stdout=subprocess.PIPE, stderr=subprocess.PIPE, check=False)
        if found.returncode == 0 and found.stdout == raw:
            overlays[name] = dict(record(raw), source_path=source_name)
        else:
            need(len(raw) <= 65536, "Noncheckpoint overlay exceeds small-input bound: " + name)
            input_name = "overlays/" + name
            dest = module.safe_path(staging, input_name)
            dest.parent.mkdir(parents=True, exist_ok=True)
            dest.write_bytes(raw)
            small[name] = input_name
    # Preserve the accepted sparse materialization. No wildcard directories or
    # broad evidence/archive fetch is admitted; every entry is a literal path.
    tracked = git(repo, "ls-files", "-t", "-z")
    materialized = set()
    for row in tracked.split(b"\0"):
        if row:
            tag, name = row[:1], row[2:].decode()
            if tag != b"S" and module.safe_path(repo, name).is_file():
                materialized.add(name)
    materialized.update(paths)
    for name in materialized:
        module.safe_path(repo, name)
        need(not any(c in name for c in "*?[!]"), "Nonliteral sparse path")
    sparse = "".join(name + "\n" for name in sorted(materialized)).encode()
    need(len(sparse) <= 1024 * 1024 and len(materialized) < 10000, "Sparse inventory exceeds bounds")
    compressed = base64.b64encode(gzip.compress(sparse, mtime=0)) + b"\n"
    need(len(compressed) <= 65536, "Compressed sparse inventory exceeds connector bound")
    (staging / "checkout-paths.txt.gz.b64").write_bytes(compressed)
    expected = {}
    for name in sorted(paths):
        raw = module.safe_path(repo, name).read_bytes()
        expected[name] = record(module.normalized_index(raw)[0] if name == module.INDEX else raw)
    request = {
        "schema": "compact-path-arcs-metadata-publication-request/v1",
        "enabled": True, "repository": module.REPO, "base_commit": module.BASE,
        "evidence_commit": module.EVIDENCE, "target_branch": module.TARGET_BRANCH,
        "publisher": record(helper.read_bytes()), "local_independent_review": record(review_raw),
        "input_files": {str(p.relative_to(staging)): record(p.read_bytes())
                        for p in sorted(staging.rglob("*")) if p.is_file()},
        "evidence_overlays": overlays, "small_overlays": small, "expected_files": expected,
        "index_policy": "Normalize only embedded data.meta.generated; preserve actual UTC builder timestamp.",
        "sparse_materialized_files": len(materialized),
        "boundary": "Metadata transport from independently accepted local proof and publication. No new Lean build, proof acceptance, source/controller/workflow change, or merge."
    }
    # Recheck the accepted files after every read and before sealing the request.
    need(module.changed_paths(repo) == paths, "Candidate path inventory changed during sealing")
    module.verify_outputs(repo, request)
    raw = (json.dumps(request, indent=2, sort_keys=True) + "\n").encode()
    need(len(raw) <= 65536, "Request exceeds small connector payload bound")
    (home / "request.json").write_bytes(raw)
    files = {str(p.relative_to(payload)): record(p.read_bytes())
             for p in sorted(home.rglob("*")) if p.is_file() and "__pycache__" not in p.parts}
    print(json.dumps({"status": "sealed-local-candidate-not-published", "base": module.BASE,
                      "request": record(raw), "tools_files": files,
                      "next": "Root reviews and uploads these immutable payload files to the isolated tools branch, then pins that commit plus request SHA256 into the workflow as the last activating commit."}, indent=2))


if __name__ == "__main__":
    main()
