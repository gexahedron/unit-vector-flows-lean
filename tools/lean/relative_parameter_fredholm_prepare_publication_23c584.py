#!/usr/bin/env python3
"""Prepare the complete reviewed structural blueprint revision for independent review.

Run the separately pinned materializer in an isolated seed checkout, then
package its actual generated files and complete receipts. This program does
not run Lean, change the Git index, commit, publish, or grant mathematical
acceptance. The later native publisher consumes these exact reviewed bytes.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import subprocess
import sys

TARGET = "continuation-analysis--parameter-fredholm"
PREFIX = "docs/validation/relative-continuation-fredholm-23c584/publication/"
MAX_FILE = 64 * 1024**2
MAX_TOTAL = 256 * 1024**2
RECEIPTS = ("materialization-plan.json", "blueprint-build.log", "blueprint-build-receipt.json",
            "comparison.log", "comparison-receipt.json", "complete-render-review.json",
            "materialization-receipt.json")


def need(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def oid(raw):
    return hashlib.sha1(f"blob {len(raw)}\0".encode() + raw).hexdigest()


def unique(pairs):
    result = {}
    for key, value in pairs:
        need(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def parse(raw):
    return json.loads(raw, object_pairs_hook=unique)


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()


def regular(path):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size <= MAX_FILE,
         "Missing, linked or oversized input")
    return path.read_bytes()


def relative(name):
    need(isinstance(name, str) and name, "Missing canonical path")
    p = PurePosixPath(name)
    need(not p.is_absolute() and ".." not in p.parts and str(p) == name and "\\" not in name,
         "Noncanonical relative path")
    return p


def git(repo, *args):
    environment = dict(os.environ, GIT_OPTIONAL_LOCKS="0", GIT_NO_REPLACE_OBJECTS="1", GIT_NO_LAZY_FETCH="1")
    result = subprocess.run(["git", "--no-replace-objects", "-C", str(repo), *args], env=environment,
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=120)
    need(result.returncode == 0, "Read-only Git command failed: " + args[0])
    return result.stdout


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--request", type=Path, required=True)
    parser.add_argument("--request-sha256", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    repo, request_path, output = args.repository.resolve(), args.request.resolve(), args.output.resolve()
    request_raw = regular(request_path)
    need(re.fullmatch(r"[0-9a-f]{64}", args.request_sha256)
         and sha(request_raw) == args.request_sha256, "Request is not independently pinned")
    request = parse(request_raw)
    need(request.get("enabled") is True, "Publication preparation request is disabled")
    need(request["action"] == TARGET and not output.exists() and not output.is_relative_to(repo),
         "Wrong action or nonisolated output")
    control = request["metadata"]["preparation_controller"]
    source = regular(Path(__file__).resolve())
    need(sha(source) == control["sha256"] and oid(source) == control["git_blob"], "Preparation controller pin differs")
    materializer_row = request["metadata"]["materializer"]
    relative(materializer_row["path"])
    materializer = repo / materializer_row["path"]
    need(materializer.resolve().is_relative_to(repo)
         and sha(regular(materializer)) == materializer_row["sha256"]
         and oid(regular(materializer)) == materializer_row["git_blob"], "Materializer pin differs")
    seed = request["expected_publication_branch_head"]
    need(git(repo, "rev-parse", "HEAD").decode().strip() == seed
         and not git(repo, "status", "--porcelain", "-z", "--untracked-files=all"),
         "Preparation requires the exact clean seed")
    output.mkdir(parents=True)
    run_directory = output / "_materialization"
    command = [sys.executable, "-B", str(materializer), "--repository", str(repo),
               "--request", str(request_path), "--request-sha256", args.request_sha256,
               "--output-dir", str(run_directory)]
    environment = dict(os.environ, PYTHONDONTWRITEBYTECODE="1")
    environment.pop("PYTHONPATH", None)
    with (output / "_materializer-driver.log").open("xb") as stream:
        result = subprocess.run(command, cwd=repo, env=environment, stdout=stream,
                                stderr=subprocess.STDOUT, timeout=1500)
    need(result.returncode == 0, "Pinned materialization or complete comparison failed")
    receipt_raw = regular(run_directory / "materialization-receipt.json")
    receipt = parse(receipt_raw)
    compare_raw = regular(run_directory / "complete-render-review.json")
    comparison = parse(compare_raw)
    need(receipt["result"] == "passed" and receipt["seed_head"] == seed
         and receipt["request_sha256"] == args.request_sha256
         and receipt["comparison_receipt_sha256"] == sha(compare_raw)
         and receipt["builder"]["exit_code"] == receipt["comparison"]["exit_code"] == 0
         and comparison["result"] == "accepted_exact_local_section_dependency_revision_and_complete_rendered_delta"
         and comparison["complete_html_compared"] is True and comparison["complete_svg_compared"] is True,
         "Materialization result is incomplete or inconsistent")
    payload = output / "artifact"
    payload.mkdir()
    files, total = {}, 0
    def retain(name, raw, before_blob):
        nonlocal total
        relative(name)
        need(name not in files and len(raw) <= MAX_FILE and total + len(raw) <= MAX_TOTAL,
             "Duplicate or oversized prepared file")
        if before_blob is None:
            need(not git(repo, "ls-tree", seed, "--", name), "Prepared receipt already exists")
        destination = payload / "files" / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        with destination.open("xb") as stream:
            stream.write(raw)
        destination.chmod(0o644)
        files[name] = {"archive_member": "files/" + name, "mode": "100644",
                       "status": "A" if before_blob is None else "M", "before_git_blob": before_blob,
                       "bytes": len(raw), "sha256": sha(raw), "git_blob": oid(raw)}
        total += len(raw)
    for name, row in receipt["files"].items():
        relative(name)
        raw = regular(repo / name)
        need(len(raw) == row["bytes"] and sha(raw) == row["sha256"] and oid(raw) == row["git_blob"],
             "Generated file changed after comparison")
        entry = git(repo, "ls-tree", seed, "--", name).decode().split()
        need(len(entry) == 4 and entry[:2] == ["100644", "blob"] and entry[3] == name,
             "Unexpected generated-file preimage")
        retain(name, raw, entry[2])
    for name in RECEIPTS:
        destination = PREFIX + name
        need(not git(repo, "ls-tree", seed, "--", destination), "Publication receipt already exists")
        retain(destination, regular(run_directory / name), None)
    retain(PREFIX + "materialization-request.json", request_raw, None)
    driver = regular(output / "_materializer-driver.log")
    retain(PREFIX + "materializer-driver.log", driver, None)
    preparation = {"schema": "relative-fredholm-publication-preparation-23c584/v1",
        "publication_base_commit": request["publication_base_commit"], "publication_seed_commit": seed,
        "materialization_request_sha256": args.request_sha256,
        "preparation_controller_sha256": sha(source), "materializer_sha256": materializer_row["sha256"],
        "complete_render_review_sha256": sha(compare_raw), "materialization_receipt_sha256": sha(receipt_raw),
        "mathematical_acceptance_granted": False, "git_index_commit_ref_or_push_mutation": False,
        "actual_generated_utc": receipt["actual_generated_utc"]}
    retain(PREFIX + "preparation.json", encoded(preparation), None)
    need(git(repo, "rev-parse", "HEAD").decode().strip() == seed
         and not git(repo, "diff", "--cached", "--no-ext-diff", "--name-only", "-z")
         and sha(regular(request_path)) == args.request_sha256
         and sha(regular(Path(__file__))) == sha(source), "Preparation inputs or index changed")
    manifest = {"schema": "relative-fredholm-prepared-publication-23c584/v1", "action": TARGET,
        "publication_base_commit": request["publication_base_commit"], "publication_seed_commit": seed,
        "materialization_request_sha256": args.request_sha256, "files": files,
        "payload_bytes": total, "complete_render_review_sha256": sha(compare_raw),
        "status": "prepared exact bytes; independent artifact review required before native publication"}
    manifest_raw = encoded(manifest)
    need(len(manifest_raw) <= 2 * 1024**2, "Oversized prepared manifest")
    with (payload / "publication-files.json").open("xb") as stream:
        stream.write(manifest_raw)
    print(json.dumps({"status": "prepared_for_independent_review", "files": len(files),
                      "payload_bytes": total, "manifest_sha256": sha(manifest_raw), "native_publication": False}))


if __name__ == "__main__":
    main()
