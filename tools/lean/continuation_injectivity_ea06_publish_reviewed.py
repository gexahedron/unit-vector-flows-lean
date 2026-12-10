#!/usr/bin/env python3
"""Publish only the independently checked ea06 evidence and eight-file delta.

This controller owns the ordinary push to the existing contribution branch.
It cannot merge a PR, change main, force-push, invoke Lean, or select another
repository. Evidence recovery and the mathematical/render reviews are separate.
"""
from __future__ import annotations

import argparse
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import urllib.parse

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/continuation-injectivity-ea06"
BASELINE = "9be8d8d1fdd271c2bebccd57bb9890de8c01b5ec"
INTEGRATION = "c9f1c578c4d0b070b8a3ee832d4df7685db03abd"
PROOF = "464dd537240853d278e3bb76c383ebbff0ecc14e"
PREFIX = "docs/validation/continuation-injectivity-ea06/hosted-48474703915-attempt-2/"
CONTROL = "docs/validation/continuation-injectivity-ea06/final-publication-control/"
SELF = "tools/lean/continuation_injectivity_ea06_publish_reviewed.py"
REPORT_SHA = "856445513c4db0b24b010eee6ef5734c385126fa270cfafc0dde693692509b71"
INDEX_SHA = "cfafba6ad7c20533ab37ce08fcd7aa4ea732ccfcc9f524c2133b07e2b2a1e4aa"
ACCEPTANCE_SHA = "50ae7a4334787477a8fec3422bf2f2ac183ab1bdc55460c20d9bb214882902f1"
PINS = {
    "tools/lean/continuation_injectivity_ea06_recover_evidence.py":
        "9b209a1f4602ff128f0dc0ab1add38ad2437becbb318e5d65eb2d93a8c922649",
    "tools/lean/continuation_injectivity_ea06_materialize_final.py":
        "892ff5bd61021a6353ec783ff396ef097ba06c23fc1307931dc6978920fce15f",
    CONTROL + "approved-metadata-delta.json":
        "12c84557e50813dcf20903a3bedc05e6c6730ea511a182f84f41cc35727d23d4",
    CONTROL + "compare_final_target_delta_main9be.py":
        "890bcf71b23a2fb5644c733fd853180a09cd1a24bf168af24da21a839b3b772a",
    PREFIX + "original-contract-acceptance.md": ACCEPTANCE_SHA,
}
CORE = {
    "README.md", "blueprint/README.md", "leftover_plan.md",
    "blueprint/milestones.json", "blueprint/atomic/catalogue.json",
    "blueprint/evidence/complete-source-audit.json",
    "blueprint/dependency_graph.svg", "blueprint/index.html",
}
EVIDENCE = {
    "verification-v6-report.json.gz", "streamed-member-index.json",
    "artifact-manifest.json", "artifact-checksum.txt", "acquisition-authority.json",
    "hosted-recovery-run-api.json", "hosted-recovery-artifact-api.json",
    "hosted-recovery-source-restoration.json", "hosted-recovery-invocation.json",
    "hosted-recovery-resource-observations.jsonl", "hosted-recovery-summary.json", "README.md",
}
RECEIPTS = {
    "materialization-plan.json": "final-materialization-plan.json",
    "blueprint-build.log": "final-blueprint-build.log",
    "blueprint-build-receipt.json": "final-blueprint-build-receipt.json",
    "comparison.log": "final-blueprint-comparison.log",
    "final-target-render-review.json": "final-target-render-review.json",
    "materialization-receipt.json": "final-materialization-receipt.json",
}
ALLOWED = CORE | {PREFIX + n for n in EVIDENCE} | {PREFIX + n for n in RECEIPTS.values()} | {
    PREFIX + "PUBLICATION.md", PREFIX + "publication-manifest.json"}


def require(value, message):
    if not value:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def oid(data):
    return hashlib.sha1(f"blob {len(data)}\0".encode() + data).hexdigest()


def parse(raw):
    def unique(pairs):
        result = {}
        for key, value in pairs:
            require(key not in result, "Duplicate JSON key")
            result[key] = value
        return result
    return json.loads(raw, object_pairs_hook=unique)


def encoded(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()


def git(repo, *args):
    environment = dict(os.environ, GIT_OPTIONAL_LOCKS="0", GIT_NO_REPLACE_OBJECTS="1", GIT_NO_LAZY_FETCH="1")
    for name in list(environment):
        if name.startswith("GIT_TRACE") or name in {"GIT_DIR", "GIT_WORK_TREE", "GIT_INDEX_FILE",
                "GIT_OBJECT_DIRECTORY", "GIT_ALTERNATE_OBJECT_DIRECTORIES"}:
            environment.pop(name)
    return subprocess.check_output(["git", "--no-replace-objects", "-C", str(repo), *args],
                                   env=environment, stderr=subprocess.PIPE, timeout=300)


def raw_file(path, limit=32 * 1024**2):
    require(path.is_file() and not path.is_symlink() and path.stat().st_size <= limit,
            "Missing, nonregular or oversized publication file")
    return path.read_bytes()


def read(repo, name):
    p = PurePosixPath(name)
    require(not p.is_absolute() and ".." not in p.parts and str(p) == name, "Unsafe repository path")
    path = repo / name
    require(path.resolve().is_relative_to(repo), "Path leaves repository")
    return raw_file(path)


def write_owned(repo, name, data):
    require(name in ALLOWED and name.startswith(PREFIX), "Write leaves owned evidence allowlist")
    path = repo / name
    require(path.parent.resolve().is_relative_to(repo), "Evidence parent leaves repository")
    path.parent.mkdir(parents=True, exist_ok=True)
    if path.exists():
        require(raw_file(path) == data, "Refusing to replace different existing evidence")
    else:
        with path.open("xb") as f:
            f.write(data)
        path.chmod(0o644)
    require(read(repo, name) == data, "Evidence copy differs")


def common(repo):
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH
            and os.environ.get("GITHUB_EVENT_NAME") == "push", "Wrong publication workflow scope")
    head = os.environ.get("GITHUB_SHA", "")
    require(re.fullmatch(r"[0-9a-f]{40}", head), "Invalid expected publication parent")
    require(git(repo, "rev-parse", "--show-toplevel").decode().strip() == str(repo)
            and git(repo, "rev-parse", "HEAD").decode().strip() == head,
            "Checkout is not at the exact activation head")
    fetch_urls = [git(repo, "remote", "get-url", "origin").decode().strip()]
    push_urls = git(repo, "remote", "get-url", "--push", "--all", "origin").decode().splitlines()
    require(len(push_urls) == 1, "Publication needs exactly one write destination")
    for url in fetch_urls + push_urls:
        origin = urllib.parse.urlsplit(url)
        require(origin.scheme == "https" and origin.hostname == "github.com"
                and origin.port in {None, 443}
                and origin.username is None and origin.password is None
                and origin.path.rstrip("/") in {"/" + REPOSITORY, "/" + REPOSITORY + ".git"}
                and not origin.query and not origin.fragment,
                "Fetch or push destination is not the authorized repository")
    git(repo, "merge-base", "--is-ancestor", INTEGRATION, head)
    git(repo, "merge-base", "--is-ancestor", BASELINE, head)
    for name, expected in PINS.items():
        actual = read(repo, name)
        require(sha(actual) == expected and git(repo, "show", head + ":" + name) == actual,
                "Reviewed controller or acceptance source changed: " + name)
    require(Path(__file__).resolve() == (repo / SELF).resolve()
            and git(repo, "show", head + ":" + SELF) == Path(__file__).read_bytes(),
            "Publisher differs from its immutable activation source")
    return head


def remote_head(repo, expected):
    result = git(repo, "ls-remote", "--exit-code", "origin", "refs/heads/" + BRANCH).decode().splitlines()
    require(result == [expected + "\trefs/heads/" + BRANCH],
            "Owned branch advanced; publication is stopped before push")


def evidence_inventory(repo, evidence, head, copy_files):
    directory = evidence / "publication"
    require(directory.is_dir() and not directory.is_symlink() and not directory.resolve().is_relative_to(repo),
            "Evidence output must remain outside the checkout")
    require({p.name for p in directory.iterdir()} == EVIDENCE, "Wrong complete evidence file set")
    summary = parse(raw_file(directory / "hosted-recovery-summary.json"))
    require(summary["expected_publication_parent"] == head and summary["repository"] == REPOSITORY
            and summary["branch"] == BRANCH and summary["proof_commit"] == PROOF
            and summary["report_sha256"] == REPORT_SHA and summary["streamed_index_sha256"] == INDEX_SHA
            and summary["invocation_exit_code"] == 0
            and summary["complete_original_report_and_index_reproduced"] is True
            and summary["semantic_acceptance_note_sha256"] == ACCEPTANCE_SHA
            and summary["gzip_roundtrip_exact_original_report"] is True,
            "Evidence recovery did not accept the exact original report")
    require(set(summary["files"]) == EVIDENCE - {"hosted-recovery-summary.json"},
            "Evidence summary inventory differs")
    result = {}
    for name in sorted(EVIDENCE):
        data = raw_file(directory / name)
        actual = {"bytes": len(data), "sha256": sha(data), "git_blob_sha1": oid(data)}
        if name != "hosted-recovery-summary.json":
            require(actual == summary["files"][name], "Evidence changed after recovery: " + name)
        if copy_files:
            write_owned(repo, PREFIX + name, data)
        else:
            require(read(repo, PREFIX + name) == data, "Copied evidence changed: " + name)
        result[PREFIX + name] = actual
    return result


def status(repo):
    rows = git(repo, "status", "--porcelain=v1", "-z", "--untracked-files=all").split(b"\0")
    result = {}
    for row in rows:
        if not row:
            continue
        require(len(row) > 3 and row[:3] in {b" M ", b"?? "},
                "Unexpected staged, deleted, renamed or conflicted change")
        name = row[3:].decode()
        require(name in ALLOWED and name not in result, "Change leaves exact publication allowlist")
        result[name] = row[:2].decode()
    # The repository intentionally ignores /docs/* and *.log. Admit only the
    # exact owned evidence paths; never add another ignored tree or file.
    ignored = git(repo, "ls-files", "--others", "--ignored", "--exclude-standard", "-z", "--", PREFIX)
    for name in ignored.decode().split("\0"):
        if name:
            require(name in ALLOWED and name.startswith(PREFIX) and name not in result,
                    "Ignored evidence leaves the exact publication allowlist")
            result[name] = "??"
    return result


def publish(repo, evidence, materialization, result_path, head):
    require(not result_path.exists() and not result_path.resolve().is_relative_to(repo),
            "Post-push result must be new and outside the checkout")
    evidence_files = evidence_inventory(repo, evidence, head, False)
    record = parse(raw_file(materialization / "materialization-receipt.json"))
    review_raw = raw_file(materialization / "final-target-render-review.json")
    review = parse(review_raw)
    require(record["result"] == "passed" and record["head"] == head
            and record["baseline"] == BASELINE and record["integration"] == INTEGRATION
            and record["proof"] == PROOF and record["builder"]["exit_code"] == 0
            and record["comparison"]["exit_code"] == 0
            and record["comparison_receipt_sha256"] == sha(review_raw)
            and record["comparator_sha256"] == PINS[CONTROL + "compare_final_target_delta_main9be.py"]
            and record["approved_delta_sha256"] == PINS[CONTROL + "approved-metadata-delta.json"]
            and record["script_sha256"] == PINS["tools/lean/continuation_injectivity_ea06_materialize_final.py"]
            and record["generated_timestamp_modified"] is False
            and record["other_tracked_changes"] == [] and set(record["files"]) == CORE,
            "Materialization receipt does not bind the reviewed actual result")
    require(review["result"] == "accepted_target_only_metadata_and_complete_rendered_delta"
            and review["comparison_source_sha256"] == record["comparator_sha256"]
            and review["candidate_page_sha256"] == record["files"]["blueprint/index.html"]["sha256"]
            and review["all_non_target_records_and_metadata_equal"] is True
            and review["complete_html_compared"] is True
            and review["complete_svg_geometry_and_routes_preserved"] is True,
            "Independent complete-page comparison is not accepted")
    require(record["status_counts_after"] == {"proved": 610, "open": 130, "conditional": 11}
            and record["nodes"] == 751 and record["arrows"] == 2008,
            "Unexpected reviewed current-main status counts")
    for name, expected in record["files"].items():
        data = read(repo, name)
        require(expected["mode"] == "100644" and stat.S_IMODE((repo / name).stat().st_mode) == 0o644
                and len(data) == expected["bytes"] and sha(data) == expected["sha256"]
                and oid(data) == expected["git_blob"], "Reviewed final bytes changed: " + name)
    require(set(git(repo, "diff", "HEAD", "--name-only", "-z").decode().split("\0")) - {""} == CORE,
            "Tracked changes are not the exact eight reviewed files")
    require(not git(repo, "diff", "--cached", "--name-only", "-z"), "Index changed before staging")
    for source, target in RECEIPTS.items():
        write_owned(repo, PREFIX + target, raw_file(materialization / source))
    note = f"""# Reviewed publication for continuation neck injectivity

The unchanged blueprint builder and complete-page comparator ran successfully
on baseline `{BASELINE}` in publication controller `{head}`. The graph has
**751 actions / 2008 arrows: 610 Formalized, 130 Open and 11 Conditional**.
This contribution changes only `continuation-maps--breaking-injectivity` from
Open to Conditional, retaining its original statement and all four needs.
The two explicit inputs are coherent corrections and the original phase slice.

[Original-contract acceptance](original-contract-acceptance.md) is the preserved
independent mathematical review. Its historical JSON/navigation companions were
lost during a workspace reset; their recorded hashes are historical observations,
not links to available files. The complete original machine report and index
have been reproduced exactly and are preserved in this directory. See
[README](README.md) for their hashes, original successful run and raw artifact.

[Final materialization](final-materialization-receipt.json) records the actual
unchanged-builder execution, real generated timestamp, all eight final file
identities and source/control pins. [Complete rendered comparison](final-target-render-review.json)
preserves every unrelated record, frozen position, route, source hash and current
manuscript. Current count summaries in three documents are separately confined
to their first active-count span. No Lean source or common compiler gate changes.

The candidate manifest is written before an ordinary push to the existing
contribution branch. Actual publication success is the later push result in
[this publication run](https://github.com/{REPOSITORY}/actions/runs/{os.environ['GITHUB_RUN_ID']}).
This controller cannot merge the pull request or update main.
"""
    write_owned(repo, PREFIX + "PUBLICATION.md", note.encode())
    candidates = status(repo)
    require(CORE <= set(candidates) and all(candidates[n] == " M" for n in CORE),
            "A reviewed core file is absent from the candidate delta")
    file_map = {}
    for name in sorted(candidates):
        data = read(repo, name)
        require(stat.S_IMODE((repo / name).stat().st_mode) == 0o644, "Unexpected candidate file mode")
        file_map[name] = {"bytes": len(data), "sha256": sha(data), "git_blob": oid(data), "mode": "100644"}
    require(sum(v["bytes"] for v in file_map.values()) <= 40 * 1024**2, "Publication exceeds reviewed scope")
    manifest = {"schema": "ea06-reviewed-publication-candidate/v1", "parent": head,
                "repository": REPOSITORY, "branch": BRANCH, "baseline": BASELINE,
                "proof": PROOF, "files": file_map, "core_files": sorted(CORE),
                "publisher_sha256": sha(Path(__file__).read_bytes()),
                "evidence_summary_sha256": evidence_files[PREFIX + "hosted-recovery-summary.json"]["sha256"],
                "materialization_receipt_sha256": sha(raw_file(materialization / "materialization-receipt.json")),
                "comparison_receipt_sha256": sha(review_raw), "remote_push_attempted_at_record_creation": False}
    write_owned(repo, PREFIX + "publication-manifest.json", encoded(manifest))
    final_changes = status(repo)
    require(set(final_changes) == set(candidates) | {PREFIX + "publication-manifest.json"},
            "Publication scope changed after candidate inventory")
    remote_head(repo, head)
    git(repo, "add", "--force", "--", *sorted(final_changes))
    staged = set(git(repo, "diff", "--cached", "--name-only", "-z").decode().split("\0")) - {""}
    require(staged == set(final_changes), "Staged inventory differs from the reviewed candidate")
    for name in sorted(staged):
        require(git(repo, "show", ":" + name) == read(repo, name), "Staged bytes differ from final checked bytes")
    git(repo, "config", "user.name", "github-actions[bot]")
    git(repo, "config", "user.email", "41898282+github-actions[bot]@users.noreply.github.com")
    git(repo, "commit", "-m", "Publish accepted continuation neck injectivity and complete checked evidence")
    commit = git(repo, "rev-parse", "HEAD").decode().strip()
    require(git(repo, "rev-parse", "HEAD^1").decode().strip() == head
            and not git(repo, "status", "--porcelain=v1", "--untracked-files=all"),
            "Final commit parent or checkout scope differs")
    committed = set(git(repo, "diff-tree", "--no-commit-id", "--name-only", "-r", "-z", "HEAD").decode().split("\0")) - {""}
    require(committed == staged, "Committed path inventory differs from reviewed staging")
    for name, expected in file_map.items():
        require(sha(git(repo, "show", "HEAD:" + name)) == expected["sha256"],
                "Committed bytes differ from reviewed candidate")
    require(git(repo, "show", "HEAD:" + PREFIX + "publication-manifest.json") == encoded(manifest),
            "Committed candidate manifest differs")
    # Preserve the complete already-reviewed candidate before attempting
    # network publication. A failed push must not lose its checked bytes.
    bundle_path = result_path.with_name("ea06-publication-candidate.bundle")
    candidate_path = result_path.with_name("ea06-publication-candidate.json")
    require(not bundle_path.exists() and not candidate_path.exists(),
            "Candidate recovery output already exists")
    git(repo, "bundle", "create", str(bundle_path), head + "..HEAD")
    git(repo, "bundle", "verify", str(bundle_path))
    bundle_data = raw_file(bundle_path, limit=64 * 1024**2)
    candidate = {"schema": "ea06-reviewed-candidate-recovery/v1",
                 "repository": REPOSITORY, "branch": BRANCH,
                 "expected_parent": head, "commit": commit,
                 "tree": git(repo, "rev-parse", "HEAD^{tree}").decode().strip(),
                 "paths": sorted(staged), "bundle_bytes": len(bundle_data),
                 "bundle_sha256": sha(bundle_data),
                 "candidate_manifest_sha256": sha(encoded(manifest)),
                 "push_attempted_at_record_creation": False,
                 "run": os.environ["GITHUB_RUN_ID"],
                 "attempt": os.environ["GITHUB_RUN_ATTEMPT"]}
    with candidate_path.open("xb") as f:
        f.write(encoded(candidate))
    remote_head(repo, head)
    # An ordinary push rejects concurrent non-fast-forward updates. On
    # failure report the sanitized actual cause and retain failure status.
    try:
        git(repo, "push", "--porcelain", "origin", "HEAD:refs/heads/" + BRANCH)
    except subprocess.CalledProcessError as exc:
        def diagnostic(data):
            value = (data or b"").decode("utf-8", errors="replace")
            value = re.sub(r"(https?://)[^/\s@]+@", r"\1[redacted]@", value)
            value = re.sub(r"(?i)(authorization:\s*)[^\r\n]+", r"\1[redacted]", value)
            value = re.sub(r"\b(?:gh[pousr]_[A-Za-z0-9]+|github_pat_[A-Za-z0-9_]+)", "[redacted]", value)
            return {"text": value[:65536], "truncated": len(value) > 65536}
        failed = dict(candidate, result="ordinary_push_failed",
                      returncode=exc.returncode, stdout=diagnostic(exc.output),
                      stderr=diagnostic(exc.stderr), ordinary_push=True,
                      forced=False, main_or_pr_merge_performed=False)
        with result_path.open("xb") as f:
            f.write(encoded(failed))
        print(json.dumps(failed), flush=True)
        raise RuntimeError("Ordinary branch push failed; sanitized cause and candidate preserved") from None
    remote_head(repo, commit)
    result = {"schema": "ea06-actual-reviewed-publication-result/v1", "result": "published",
              "repository": REPOSITORY, "branch": BRANCH, "expected_parent": head,
              "commit": commit, "tree": git(repo, "rev-parse", "HEAD^{tree}").decode().strip(),
              "paths": sorted(staged), "ordinary_push": True, "forced": False,
              "main_or_pr_merge_performed": False, "run": os.environ["GITHUB_RUN_ID"],
              "attempt": os.environ["GITHUB_RUN_ATTEMPT"]}
    with result_path.open("xb") as f:
        f.write(encoded(result))
    print(json.dumps(result), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=["preflight", "copy-evidence", "publish"])
    parser.add_argument("--repository", type=Path, required=True)
    parser.add_argument("--evidence", type=Path)
    parser.add_argument("--materialization", type=Path)
    parser.add_argument("--result", type=Path)
    args = parser.parse_args()
    repo = args.repository.resolve()
    head = common(repo)
    remote_head(repo, head)
    if args.phase == "preflight":
        require(not git(repo, "status", "--porcelain=v1", "--untracked-files=all"), "Activation checkout is not clean")
        print(json.dumps({"phase": "preflight_passed", "head": head, "pins": len(PINS)}))
    elif args.phase == "copy-evidence":
        require(args.evidence is not None, "Missing evidence directory")
        require(not git(repo, "status", "--porcelain=v1", "--untracked-files=all"), "Checkout changed before evidence copy")
        files = evidence_inventory(repo, args.evidence.resolve(), head, True)
        require(set(status(repo)) == set(files), "Evidence copy introduced another change")
        print(json.dumps({"phase": "evidence_copied", "files": len(files)}))
    else:
        require(args.evidence is not None and args.materialization is not None and args.result is not None,
                "Missing accepted publication input")
        publish(repo, args.evidence.resolve(), args.materialization.resolve(), args.result.resolve(), head)


if __name__ == "__main__":
    main()

