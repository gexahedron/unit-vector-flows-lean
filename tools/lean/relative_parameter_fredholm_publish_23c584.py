#!/usr/bin/env python3
"""Publish only an independently reviewed, complete materialization artifact.

This transport never runs Lean or the blueprint builder. It verifies the exact
prepared bytes, creates one ordinary feature-branch commit, and checks current
main and the advertised old feature head immediately before a non-force push.
The checked-in request is disabled and has no accepted artifact identifiers.
"""
from __future__ import annotations

import argparse
import base64
import hashlib
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import tempfile
import zipfile

REPO = "gexahedron/unit-vector-flows-lean"
REPO_ID = 1477884363
CONTROL_BRANCH = "codex/23c584-parameter-fredholm-publish-control"
PUBLICATION_BRANCH = "codex/23c584-parameter-fredholm-publication"
WORKFLOW = ".github/workflows/relative-parameter-fredholm-publish-23c584.yml"
SELF = "tools/lean/relative_parameter_fredholm_publish_23c584.py"
TARGET = "continuation-analysis--parameter-fredholm"
CORE = {"blueprint/milestones.json", "blueprint/atomic/catalogue.json",
        "blueprint/evidence/complete-source-audit.json", "blueprint/index.html",
        "blueprint/dependency_graph.svg", "blueprint/layout-audit.json",
        "blueprint/frozen.json", "blueprint/frozen_layout.json",
        "blueprint/frozen.lock.json"}
COUNT_DOCS = {"README.md", "blueprint/README.md", "leftover_plan.md"}
RECEIPT_PREFIX = "docs/validation/relative-continuation-fredholm-23c584/publication/"
MAX_METADATA = 2 * 1024**2
MAX_MEMBER = 64 * 1024**2
MAX_PAYLOAD = 256 * 1024**2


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


def regular(path, maximum=MAX_MEMBER):
    need(path.is_file() and not path.is_symlink() and path.stat().st_size <= maximum,
         "Missing, linked or oversized input")
    return path.read_bytes()


def relative(name):
    need(isinstance(name, str) and name, "Missing relative path")
    p = PurePosixPath(name)
    need(not p.is_absolute() and ".." not in p.parts and str(p) == name and "\\" not in name,
         "Noncanonical relative path")
    return p


def git(repo, *args):
    environment = dict(os.environ, GIT_NO_REPLACE_OBJECTS="1", GIT_NO_LAZY_FETCH="1")
    result = subprocess.run(["git", "--no-replace-objects", "-C", str(repo), *args],
                            env=environment, stdout=subprocess.PIPE,
                            stderr=subprocess.PIPE, timeout=180)
    need(result.returncode == 0, "Git operation failed: " + args[0])
    return result.stdout


def api(endpoint):
    result = subprocess.run(["gh", "api", "--method", "GET", endpoint],
                            stdout=subprocess.PIPE, stderr=subprocess.PIPE, timeout=120)
    need(result.returncode == 0 and len(result.stdout) <= MAX_METADATA,
         "Bounded authenticated GitHub metadata read failed")
    return parse(result.stdout)


def refs(repo):
    wanted = {"refs/heads/main", "refs/heads/" + PUBLICATION_BRANCH}
    rows = git(repo, "ls-remote", "--heads", "origin", *sorted(wanted)).decode().splitlines()
    values = {}
    for row in rows:
        commit, name = row.split()
        need(name in wanted and name not in values and re.fullmatch(r"[0-9a-f]{40}", commit),
             "Unexpected remote reference advertisement")
        values[name] = commit
    need(set(values) == wanted, "Missing current main or publication seed ref")
    return values


def changes(repo, before, after):
    fields = git(repo, "diff", "--name-status", "--no-renames", "-z", before, after, "--").split(b"\0")
    need(fields[-1] == b"" and (len(fields) - 1) % 2 == 0, "Malformed complete tree diff")
    return [(fields[i].decode(), fields[i + 1].decode()) for i in range(0, len(fields) - 1, 2)]


def entries(repo, tree, paths):
    result = {}
    for line in git(repo, "ls-tree", "-z", tree, "--", *sorted(paths)).split(b"\0"):
        if line:
            header, name = line.split(b"\t", 1)
            result[name.decode()] = tuple(header.decode().split())
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--request", type=Path, required=True)
    parser.add_argument("--request-sha256", required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    request_path = args.request.resolve()
    request_raw = regular(request_path, MAX_METADATA)
    need(re.fullmatch(r"[0-9a-f]{64}", args.request_sha256)
         and sha(request_raw) == args.request_sha256, "Request is not independently pinned")
    request = parse(request_raw)
    # This gate precedes credentials, API access, output creation and Git writes.
    need(request.get("enabled") is True, "Native publication request is disabled")
    need(request.get("schema") == "relative-fredholm-native-publication-23c584/v1"
         and request.get("repository") == {"full_name": REPO, "id": REPO_ID}
         and request.get("action") == TARGET, "Wrong publication scope")
    base, seed = request["publication_base_commit"], request["publication_seed_commit"]
    need(re.fullmatch(r"[0-9a-f]{40}", base or "") and re.fullmatch(r"[0-9a-f]{40}", seed or ""),
         "Missing reviewed main or seed identity")
    need(request["publication_branch"] == PUBLICATION_BRANCH and request["force_push"] is False
         and request["push_main"] is False and request["merge_pr"] is False,
         "Unexpected mutation authority")
    repo = Path.cwd().resolve()
    output = args.output.resolve()
    need(not output.exists() and not output.is_relative_to(repo), "Output must be new and outside control checkout")
    head = os.environ.get("GITHUB_SHA", "")
    ref = "refs/heads/" + CONTROL_BRANCH
    need(os.environ.get("GITHUB_ACTIONS") == "true" and os.environ.get("GITHUB_EVENT_NAME") == "push"
         and os.environ.get("GITHUB_REPOSITORY") == REPO and os.environ.get("GITHUB_REF") == ref
         and os.environ.get("GITHUB_WORKFLOW_SHA") == head
         and os.environ.get("GITHUB_WORKFLOW_REF") == REPO + "/" + WORKFLOW + "@" + ref,
         "Wrong control workflow event")
    event = parse(regular(Path(os.environ["GITHUB_EVENT_PATH"]), MAX_METADATA))
    need(event["repository"]["id"] == REPO_ID and event["repository"]["full_name"] == REPO
         and event["ref"] == ref and event["after"] == head and not event.get("deleted"),
         "Control push event differs")
    need(git(repo, "rev-parse", "HEAD").decode().strip() == head
         and not git(repo, "status", "--porcelain", "-z", "--untracked-files=all"),
         "Control checkout is not the exact clean event head")
    source = regular(Path(__file__).resolve())
    need(Path(__file__).resolve() == repo / SELF and sha(source) == request["publisher_sha256"]
         and oid(source) == request["publisher_git_blob"], "Publisher source pin differs")
    need(git(repo, "remote", "get-url", "origin").decode().strip() in
         ("https://github.com/" + REPO, "https://github.com/" + REPO + ".git"), "Unexpected origin")
    provider = request["prepared_artifact"]
    for field in ("run_id", "attempt", "job_id", "workflow_id", "artifact_id", "bytes"):
        need(type(provider.get(field)) is int and provider[field] > 0, "Missing prepared artifact identity")
    need(provider["bytes"] <= MAX_PAYLOAD and re.fullmatch(r"[0-9a-f]{64}", provider["sha256"] or "")
         and re.fullmatch(r"[0-9a-f]{40}", provider["head_commit"] or ""), "Malformed prepared artifact pin")
    run = api(f"repos/{REPO}/actions/runs/{provider['run_id']}/attempts/{provider['attempt']}")
    need(run["repository"]["id"] == REPO_ID and run["head_repository"]["id"] == REPO_ID
         and run["id"] == provider["run_id"] and run["run_attempt"] == provider["attempt"]
         and run["head_sha"] == provider["head_commit"] and run["workflow_id"] == provider["workflow_id"]
         and run["path"] == provider["workflow_path"] and run["status"] == "completed"
         and run["conclusion"] == "success", "Prepared artifact producer differs or failed")
    jobs = api(f"repos/{REPO}/actions/runs/{provider['run_id']}/attempts/{provider['attempt']}/jobs?per_page=100")
    need(jobs["total_count"] == 1 and len(jobs["jobs"]) == 1, "Unexpected preparation job inventory")
    job = jobs["jobs"][0]
    need(job["id"] == provider["job_id"] and job["run_id"] == provider["run_id"]
         and job["status"] == "completed" and job["conclusion"] == "success", "Preparation job did not pass")
    artifact = api(f"repos/{REPO}/actions/artifacts/{provider['artifact_id']}")
    need(artifact["id"] == provider["artifact_id"] and artifact["name"] == provider["name"]
         and artifact["size_in_bytes"] == provider["bytes"]
         and artifact["digest"] == "sha256:" + provider["sha256"] and not artifact["expired"]
         and artifact["workflow_run"]["id"] == provider["run_id"]
         and artifact["workflow_run"]["head_sha"] == provider["head_commit"], "Prepared artifact binding differs")
    approved_review = request["independent_candidate_review"]
    relative(approved_review["path"])
    need(re.fullmatch(r"[0-9a-f]{40}", approved_review["commit"] or ""), "Missing candidate review commit")
    review_file = api(f"repos/{REPO}/contents/{approved_review['path']}?ref={approved_review['commit']}")
    need(review_file["type"] == "file" and review_file["encoding"] == "base64", "Review is not a regular Git file")
    review_raw = base64.b64decode(review_file["content"].replace("\n", ""), validate=True)
    need(sha(review_raw) == approved_review["sha256"] and oid(review_raw) == review_file["sha"], "Candidate review changed")
    independent = parse(review_raw)
    need(independent["result"] == "accepted_exact_materialized_publication"
         and independent["artifact_id"] == provider["artifact_id"]
         and independent["artifact_sha256"] == provider["sha256"]
         and independent["manifest_sha256"] == request["manifest_sha256"]
         and independent["publication_base_commit"] == base
         and independent["publication_seed_commit"] == seed,
         "Independent review does not accept this exact prepared candidate")
    expected_refs = {"refs/heads/main": base, "refs/heads/" + PUBLICATION_BRANCH: seed}
    need(refs(repo) == expected_refs, "Main or publication seed changed before preparation")
    git(repo, "fetch", "--no-tags", "origin", "refs/heads/main", "refs/heads/" + PUBLICATION_BRANCH)
    git(repo, "merge-base", "--is-ancestor", base, seed)
    output.mkdir(parents=True)
    with tempfile.TemporaryDirectory(prefix="fredholm-publication-23c584-") as temporary:
        temporary = Path(temporary)
        outer = temporary / "prepared.zip"
        with outer.open("xb") as stream:
            downloaded = subprocess.run(["gh", "api", "--method", "GET",
                f"repos/{REPO}/actions/artifacts/{provider['artifact_id']}/zip"],
                stdout=stream, stderr=subprocess.PIPE, timeout=300)
        need(downloaded.returncode == 0 and outer.stat().st_size == provider["bytes"], "Prepared download failed or has wrong size")
        with outer.open("rb") as stream:
            need(hashlib.file_digest(stream, "sha256").hexdigest() == provider["sha256"], "Prepared archive digest differs")
        with zipfile.ZipFile(outer) as archive:
            infos = archive.infolist()
            names = [entry.filename for entry in infos]
            need(len(names) == len(set(names)) and "publication-files.json" in names
                 and all(not entry.is_dir() and not stat.S_ISLNK(entry.external_attr >> 16)
                         and not entry.flag_bits & 1 and entry.file_size <= MAX_MEMBER for entry in infos)
                 and sum(entry.file_size for entry in infos) <= MAX_PAYLOAD, "Unexpected archive structure or size")
            manifest_raw = archive.read("publication-files.json")
            need(len(manifest_raw) <= MAX_METADATA and sha(manifest_raw) == request["manifest_sha256"], "Prepared manifest differs")
            manifest = parse(manifest_raw)
            need(manifest["schema"] == "relative-fredholm-prepared-publication-23c584/v1"
                 and manifest["action"] == TARGET and manifest["publication_base_commit"] == base
                 and manifest["publication_seed_commit"] == seed, "Prepared manifest scope differs")
            files = manifest["files"]
            need(files == independent["files"] and files == request["approved_tree_delta"]
                 and CORE <= set(files), "Prepared file inventory differs from independent review")
            for name, row in files.items():
                relative(name)
                need(name in CORE | COUNT_DOCS or name.startswith(RECEIPT_PREFIX), "Destination leaves exact metadata scope")
                need(row["archive_member"] == "files/" + name and row["mode"] == "100644"
                     and row["status"] == ("M" if name in CORE | COUNT_DOCS else "A"), "Unexpected destination mode or operation")
            need(set(names) == {"publication-files.json"} | {r["archive_member"] for r in files.values()},
                 "Archive contains omitted or extra payload bytes")
            bodies = {}
            for name, row in files.items():
                raw = archive.read(row["archive_member"])
                need(len(raw) == row["bytes"] and sha(raw) == row["sha256"] and oid(raw) == row["git_blob"],
                     "Complete prepared file bytes differ: " + name)
                bodies[name] = raw
        candidate = temporary / "candidate"
        git(repo, "worktree", "add", "--detach", str(candidate), seed)
        need(not git(candidate, "status", "--porcelain", "-z", "--untracked-files=all"), "Seed checkout is not clean")
        before_tree = git(candidate, "rev-parse", "HEAD^{tree}").decode().strip()
        before_entries = entries(candidate, "HEAD", files)
        for name, row in files.items():
            if row["status"] == "M":
                need(before_entries.get(name) == ("100644", "blob", row["before_git_blob"])
                     and row["before_git_blob"] != row["git_blob"], "Modified-file preimage differs")
            else:
                need(name not in before_entries and row["before_git_blob"] is None, "Added receipt already exists")
            destination = candidate / name
            need(destination.resolve().is_relative_to(candidate) and not destination.is_symlink(), "Linked or escaping destination")
            destination.parent.mkdir(parents=True, exist_ok=True)
            destination.write_bytes(bodies[name])
            destination.chmod(0o644)
        git(candidate, "add", "-f", "--", *sorted(files))
        tree = git(candidate, "write-tree").decode().strip()
        expected_changes = sorted((row["status"], name) for name, row in files.items())
        need(sorted(changes(candidate, before_tree, tree)) == expected_changes
             and entries(candidate, tree, files) == {name: ("100644", "blob", row["git_blob"]) for name, row in files.items()},
             "Complete proposed Git tree differs from the exact approved delta")
        hooks = temporary / "hooks"
        hooks.mkdir()
        git(candidate, "-c", "core.hooksPath=" + str(hooks), "-c", "user.name=github-actions[bot]",
            "-c", "user.email=41898282+github-actions[bot]@users.noreply.github.com", "commit", "--quiet",
            "--no-gpg-sign", "-m", "Formalize the retained relative parameter Fredholm action (23c584)")
        published = git(candidate, "rev-parse", "HEAD").decode().strip()
        need(git(candidate, "rev-list", "--parents", "-n", "1", published).decode().split() == [published, seed]
             and git(candidate, "rev-parse", "HEAD^{tree}").decode().strip() == tree,
             "Publication commit is not the reviewed single-parent change")
        need(refs(candidate) == expected_refs, "Main or seed changed before push")
        hook = hooks / "pre-push"
        hook.write_text("#!/usr/bin/env python3\nimport subprocess,sys\n"
            "rows=[line.split() for line in sys.stdin if line.strip()]\n"
            f"ok=(len(rows)==1 and len(rows[0])==4 and rows[0][1]=={published!r}"
            f" and rows[0][2]=={'refs/heads/' + PUBLICATION_BRANCH!r} and rows[0][3]=={seed!r})\n"
            "r=subprocess.run(['git','ls-remote','--heads','origin','refs/heads/main'],capture_output=True,text=True)\n"
            f"ok=ok and r.returncode==0 and r.stdout.split()==[{base!r},'refs/heads/main']\n"
            "sys.exit(0 if ok else 1)\n")
        hook.chmod(0o755)
        need(sha(regular(request_path, MAX_METADATA)) == args.request_sha256
             and sha(regular(repo / SELF)) == request["publisher_sha256"], "Request or publisher changed")
        candidate_receipt = {"schema": "relative-fredholm-native-publication-candidate-23c584/v1",
            "result": "exact_reviewed_candidate_prepared; push_not_yet_attempted",
            "commit": published, "tree": tree, "previous_head": seed, "reviewed_main": base,
            "request_sha256": args.request_sha256, "artifact_id": provider["artifact_id"],
            "artifact_sha256": provider["sha256"], "manifest_sha256": request["manifest_sha256"],
            "files": files, "all_other_tree_entries_preserved": True,
            "lean_or_builder_execution": False, "main_push_or_force_or_merge": False,
            "new_mathematical_acceptance_granted": False}
        candidate_bytes = encoded(candidate_receipt)
        need(len(candidate_bytes) <= MAX_METADATA, "Oversized pre-push candidate receipt")
        with (output / "publication-candidate.json").open("xb") as stream:
            stream.write(candidate_bytes)
        git(candidate, "-c", "core.hooksPath=" + str(hooks), "-c", "push.followTags=false",
            "push", "--porcelain", "--no-follow-tags", "origin", published + ":refs/heads/" + PUBLICATION_BRANCH)
        final_refs = refs(candidate)
        need(final_refs["refs/heads/" + PUBLICATION_BRANCH] == published, "Publication ref was not confirmed")
        result = {"schema": "relative-fredholm-native-publication-result-23c584/v1",
            "result": "published_exact_reviewed_metadata", "commit": published, "tree": tree,
            "previous_head": seed, "reviewed_main": base, "main_after_push": final_refs["refs/heads/main"],
            "main_changed_after_final_check": final_refs["refs/heads/main"] != base,
            "request_sha256": args.request_sha256, "artifact_sha256": provider["sha256"],
            "manifest_sha256": request["manifest_sha256"], "files": files,
            "all_other_tree_entries_preserved": True, "lean_or_builder_execution": False,
            "main_push_or_force_or_merge": False, "new_mathematical_acceptance_granted": False}
        with (output / "publication-receipt.json").open("xb") as stream:
            stream.write(encoded(result))
        git(repo, "worktree", "remove", str(candidate))
    print(json.dumps({k: result[k] for k in ("result", "commit", "tree", "main_changed_after_final_check")}))


if __name__ == "__main__":
    main()
