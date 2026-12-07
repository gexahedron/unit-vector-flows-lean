#!/usr/bin/env python3
"""Run the unchanged guarded integration; publish only an unreferenced candidate."""
import argparse
import base64
import hashlib
import importlib.util
import io
import json
import os
from pathlib import Path, PurePosixPath
import re
import stat
import subprocess
import sys
import urllib.error
import urllib.parse
import urllib.request
import zipfile

BASE = Path(__file__).resolve().parent
PIN = json.loads((BASE / "pin.json").read_text())
REPOSITORY = "gexahedron/unit-vector-flows-lean"
API = "https://api.github.com/repos/" + REPOSITORY + "/"
WORK = Path(os.environ["GITHUB_WORKSPACE"]).resolve()
HELPER_REPO = BASE.parents[2]
TARGET = WORK / "target"
ROOT = Path(os.environ["RUNNER_TEMP"]).resolve() / "continuation-universal-integration-215c"
EVIDENCE = ROOT / "evidence"
OUTPUT = ROOT / "integrated"
PUBLICATION = ROOT / "publication"
REVIEW_PATH = "blueprint/evidence/native-continuation-universal-publication-review.json"
HELPER = BASE / "integrate_blueprint.py"
CHECKER = BASE / "check_actual_diff.py"

def require(value, message):
    if not value:
        raise RuntimeError(message)

def digest(raw):
    return hashlib.sha256(raw).hexdigest()

def git_blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()

def pretty(value):
    return (json.dumps(value, indent=2, sort_keys=True) + "\n").encode()

def git(*arguments, data=None, env=None):
    return subprocess.check_output(["git", "-C", str(TARGET), *arguments],
                                   input=data, env=env).decode().strip()

def checked_path(root, relative):
    p = PurePosixPath(relative)
    require(isinstance(relative, str) and relative and not p.is_absolute()
            and "\\" not in relative and p.as_posix() == relative
            and all(x not in ("", ".", "..") for x in p.parts), "Unsafe relative path")
    result = root.joinpath(*p.parts)
    for parent in [result, *result.parents]:
        if parent == root:
            break
        require(not parent.is_symlink(), "Symlink in input or output")
    require(result.resolve().is_relative_to(root.resolve()), "Path escaped root")
    return result

def save(path, raw):
    require(not path.is_symlink(), "Refusing symlink destination")
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_bytes(raw)

class NoRedirect(urllib.request.HTTPRedirectHandler):
    def redirect_request(self, req, fp, code, msg, headers, newurl):
        return None

def api(path, payload=None):
    require(not path.startswith("/") and ".." not in path and "://" not in path,
            "Invalid repository API path")
    method = "POST" if payload is not None else "GET"
    if method == "POST":
        require(ARGS.phase == "publish" and path in
                {"git/blobs", "git/trees", "git/commits"}, "Unapproved API mutation")
    token = os.environ.get("GH_TOKEN")
    require(token and "\n" not in token, "GitHub API token is absent")
    headers = {"Authorization": "Bearer " + token,
               "Accept": "application/vnd.github+json",
               "X-GitHub-Api-Version": "2022-11-28",
               "User-Agent": "continuation-universal-215c-integration"}
    raw = None if payload is None else json.dumps(payload).encode()
    if raw is not None:
        headers["Content-Type"] = "application/json"
    request = urllib.request.Request(API + path, data=raw, headers=headers, method=method)
    with urllib.request.build_opener(NoRedirect).open(request, timeout=120) as response:
        result = response.read(4 * 1024 * 1024 + 1)
        require(len(result) <= 4 * 1024 * 1024, "API response exceeds bound")
        return json.loads(result)

def check_execution():
    require(os.environ["GITHUB_REPOSITORY"] == REPOSITORY
            and os.environ["GITHUB_EVENT_NAME"] == "pull_request"
            and os.environ["GITHUB_HEAD_REF"] == PIN["integration_branch"],
            "Unexpected execution context")
    event = json.loads(Path(os.environ["GITHUB_EVENT_PATH"]).read_text())
    pull = event["pull_request"]
    require(pull["base"]["ref"] == "main" and pull["head"]["ref"] == PIN["integration_branch"]
            and pull["head"]["repo"]["full_name"] == REPOSITORY
            and pull["head"]["repo"]["id"] == PIN["repository_id"]
            and event["repository"]["full_name"] == REPOSITORY
            and event["repository"]["id"] == PIN["repository_id"], "Unexpected pull request")
    head = subprocess.check_output(["git", "-C", str(HELPER_REPO),
                                    "rev-parse", "HEAD"]).decode().strip()
    require(head == pull["head"]["sha"], "Runner checkout differs from event head")
    require(git("rev-parse", "HEAD") == PIN["target_head"]
            and git("rev-parse", "HEAD^{tree}") == PIN["target_tree"],
            "Target checkout moved")
    require(digest(HELPER.read_bytes()) == PIN["helper_sha256"]
            and git_blob(HELPER.read_bytes()) == PIN["helper_blob"],
            "Approved integration helper changed")
    require(git_blob(Path(__file__).read_bytes()) == PIN["runner_blob"],
            "Published runner bytes differ")
    require(git_blob(CHECKER.read_bytes()) == PIN["checker_blob"],
            "Independent actual-diff verifier changed")
    return {"run_id": os.environ["GITHUB_RUN_ID"],
            "run_attempt": os.environ["GITHUB_RUN_ATTEMPT"],
            "workflow_head": head,
            "workflow_event_commit": os.environ["GITHUB_SHA"],
            "workflow_definition_commit": os.environ["GITHUB_WORKFLOW_SHA"],
            "workflow_ref": os.environ["GITHUB_WORKFLOW_REF"],
            "branch": PIN["integration_branch"], "repository": REPOSITORY,
            "pin_sha256": digest((BASE / "pin.json").read_bytes()),
            "runner_sha256": digest(Path(__file__).read_bytes()),
            "checker_sha256": digest(CHECKER.read_bytes()),
            "helper_sha256": PIN["helper_sha256"], "helper_blob": PIN["helper_blob"]}

def authenticate_execution(execution):
    current = api("actions/runs/" + execution["run_id"])
    require(current["id"] == int(execution["run_id"])
            and current["run_attempt"] == int(execution["run_attempt"])
            and current["status"] == "in_progress" and current["conclusion"] is None
            and current["event"] == "pull_request"
            and current["head_sha"] == execution["workflow_head"]
            and current["head_branch"] == PIN["integration_branch"]
            and current["path"] == PIN["integration_workflow"],
            "Current integration workflow identity differs")
    for name in ("repository", "head_repository"):
        require(current[name]["full_name"] == REPOSITORY
                and current[name]["id"] == PIN["repository_id"],
                "Current integration repository differs")
    ref = execution["workflow_definition_commit"]
    require(re.fullmatch("[0-9a-f]{40}", ref) is not None, "Invalid workflow definition commit")
    workflow = api("contents/" + PIN["integration_workflow"] + "?ref=" + ref)
    require(workflow["type"] == "file" and workflow["sha"] == PIN["workflow_blob"]
            and workflow["encoding"] == "base64", "Executed workflow bytes differ")
    raw = base64.b64decode(workflow["content"], validate=False)
    require(git_blob(raw) == PIN["workflow_blob"], "Executed workflow content binding failed")
    return {"run_id": current["id"], "run_attempt": current["run_attempt"],
            "observed_status": current["status"], "head_sha": current["head_sha"],
            "workflow_path": current["path"], "workflow_blob": PIN["workflow_blob"],
            "workflow_definition_commit": ref,
            "workflow_sha256": digest(raw)}

def authenticate_review():
    run = api("actions/runs/" + str(PIN["review_run_id"]))
    require(run["id"] == PIN["review_run_id"] and run["run_attempt"] == 1
            and run["status"] == "completed" and run["conclusion"] == "success"
            and run["event"] == "pull_request" and run["head_sha"] == PIN["review_head"]
            and run["head_branch"] == PIN["review_branch"]
            and run["path"] == PIN["review_workflow"]
            and run["workflow_id"] == PIN["review_workflow_id"], "Reviewer run differs")
    for name in ("repository", "head_repository"):
        require(run[name]["full_name"] == REPOSITORY
                and run[name]["id"] == PIN["repository_id"], "Reviewer repository differs")
    commit = api("git/commits/" + PIN["review_head"])
    require(commit["sha"] == PIN["review_head"]
            and commit["tree"]["sha"] == PIN["review_tree"], "Reviewer tree differs")
    artifact = api("actions/artifacts/" + str(PIN["artifact_id"]))
    require(artifact["id"] == PIN["artifact_id"] and not artifact["expired"]
            and artifact["name"] == PIN["artifact_name"]
            and artifact["size_in_bytes"] == PIN["artifact_bytes"]
            and artifact["digest"] == "sha256:" + PIN["artifact_sha256"],
            "Reviewer artifact differs")
    binding = artifact["workflow_run"]
    require(binding["id"] == PIN["review_run_id"]
            and binding["head_sha"] == PIN["review_head"]
            and binding["head_branch"] == PIN["review_branch"]
            and binding["repository_id"] == PIN["repository_id"]
            and binding["head_repository_id"] == PIN["repository_id"], "Artifact run differs")
    return {"run": run, "artifact": artifact, "review_commit": commit}

def download_archive():
    token = os.environ["GH_TOKEN"]
    request = urllib.request.Request(
        API + "actions/artifacts/" + str(PIN["artifact_id"]) + "/zip",
        headers={"Authorization": "Bearer " + token,
                 "Accept": "application/vnd.github+json",
                 "X-GitHub-Api-Version": "2022-11-28"})
    try:
        urllib.request.build_opener(NoRedirect).open(request, timeout=90)
    except urllib.error.HTTPError as error:
        require(error.code in (301, 302, 303, 307, 308), "Artifact download did not redirect")
        location = error.headers["Location"]
    else:
        raise RuntimeError("Expected bounded artifact redirect")
    url = urllib.parse.urlsplit(location)
    require(url.scheme == "https" and not url.username and not url.password
            and url.hostname is not None
            and (url.hostname.endswith(".blob.core.windows.net")
                 or url.hostname.endswith(".actions.githubusercontent.com")
                 or url.hostname == "objects.githubusercontent.com"),
            "Unexpected artifact download host")
    # The signed download receives no GitHub authorization header.
    with urllib.request.build_opener(NoRedirect).open(location, timeout=120) as response:
        raw = response.read(PIN["artifact_bytes"] + 1)
    require(len(raw) == PIN["artifact_bytes"]
            and digest(raw) == PIN["artifact_sha256"], "Archive byte binding failed")
    return raw

def check_evidence_files():
    for row in PIN["evidence_files"]:
        raw = checked_path(EVIDENCE, row["path"]).read_bytes()
        require(len(raw) == row["bytes"] and digest(raw) == row["sha256"]
                and git_blob(raw) == row["git_blob"], "Accepted durable file changed")
    for path, expected in PIN["metadata_sha256"].items():
        require(digest(checked_path(EVIDENCE, path).read_bytes()) == expected,
                "Reconstructed metadata differs")

def prepare():
    execution = check_execution()
    current_provider = authenticate_execution(execution)
    require(not ROOT.exists() and not git("status", "--porcelain"),
            "Preparation requires a new directory and clean checkout")
    target = api("git/commits/" + PIN["target_head"])
    require(target["tree"]["sha"] == PIN["target_tree"], "Published target tree differs")
    proof_ref = api("git/ref/heads/" + PIN["proof_branch"])
    require(proof_ref["object"]["sha"] == PIN["target_head"], "Proof branch moved")
    provider = authenticate_review()
    raw = download_archive()
    expected = {r["path"].removeprefix("blueprint/evidence/"): r
                for r in PIN["evidence_files"]}
    require(len(expected) == 25 and all(r["path"].startswith("blueprint/evidence/")
            for r in PIN["evidence_files"]), "Evidence pin inventory differs")
    with zipfile.ZipFile(io.BytesIO(raw)) as archive:
        entries = archive.infolist()
        require(len(entries) == 25 and len({x.filename for x in entries}) == 25
                and {x.filename for x in entries} == set(expected),
                "Unexpected or duplicate archive members")
        require(sum(x.file_size for x in entries) == 9362847, "Uncompressed inventory differs")
        for entry in entries:
            row = expected[entry.filename]
            kind = stat.S_IFMT(entry.external_attr >> 16)
            require(not entry.is_dir() and kind in (0, stat.S_IFREG)
                    and not (entry.flag_bits & 1) and entry.file_size == row["bytes"],
                    "Non-regular, encrypted or wrong-size member")
            content = archive.read(entry)
            require(len(content) == row["bytes"] and digest(content) == row["sha256"]
                    and git_blob(content) == row["git_blob"], "Member digest differs")
            save(checked_path(EVIDENCE, row["path"]), content)
    report_path = "blueprint/evidence/native-continuation-universal-build.json"
    report = json.loads(checked_path(EVIDENCE, report_path).read_bytes())
    require(report["proof_source_commit"] == PIN["proof_source_commit"]
            and report["provider"]["run_id"] == PIN["producer_run_id"]
            and report["independent_review"]["run_id"] == str(PIN["review_run_id"])
            and report["independent_review"]["reviewer_head"] == PIN["review_head"]
            and report["status"] == "independently-reviewed-nine-root-strict-success",
            "Accepted report identity differs")
    manifest_path = report["full_evidence"]["durable_repository_manifest"]
    manifest = json.loads(checked_path(EVIDENCE, manifest_path).read_bytes())
    paths = sorted(set(manifest["files"]) | {manifest_path, report_path})
    require(set(paths) == {r["path"] for r in PIN["evidence_files"]},
            "Durable manifest path inventory differs")
    save(EVIDENCE / "paths.json", (json.dumps(paths, indent=2) + "\n").encode())
    context = {"schema": "continuation-universal-reviewed-output-context/v1",
               "proof_source_commit": report["proof_source_commit"],
               "producer_run_id": report["provider"]["run_id"],
               "review_run_id": report["independent_review"]["run_id"],
               "reviewer_head": report["independent_review"]["reviewer_head"],
               "status": report["status"]}
    save(EVIDENCE / "context.json", (json.dumps(context, sort_keys=True) + "\n").encode())
    check_evidence_files()
    save(PUBLICATION / "review-provider.json", pretty(provider))
    save(PUBLICATION / "preparation.json", pretty({
        "schema": "continuation-universal-hosted-integration-preparation/v1",
        "status": "authenticated", "execution": execution, "current_workflow": current_provider,
        "target_head": PIN["target_head"],
        "target_tree": PIN["target_tree"], "accepted_artifact": {
            k: PIN[k] for k in ("artifact_id", "artifact_bytes", "artifact_sha256",
                               "review_run_id", "review_head", "review_tree")},
        "durable_files": 25, "metadata_reconstruction":
            "Exact immutable preserve() serialization from authenticated report/manifest fields."}))
    print("CONTINUATION_INTEGRATION_PREPARED", json.dumps({"files": 25, "target": PIN["target_head"]}))

def validated_actual_report():
    raw = (PUBLICATION / "actual-diff.json").read_bytes()
    require(len(raw) <= 20 * 1024, "Independent actual-diff report exceeds approved bound")
    actual = json.loads(raw)
    require(actual["schema"] == "native-continuation-universal-independent-actual-diff/v1"
            and actual["verdict"] == "PASS"
            and actual["status"] == "actual-post-helper-diff-verified"
            and actual["parent_commit"] == actual["integration_head"] == PIN["target_head"]
            and actual["parent_tree"] == PIN["target_tree"]
            and actual["proof_source_commit"] == PIN["proof_source_commit"]
            and actual["helper_sha256"] == PIN["helper_sha256"]
            and actual["verifier_sha256"] == digest(CHECKER.read_bytes())
            and actual["producer_run_id"] == PIN["producer_run_id"]
            and actual["independent_evidence_review_run_id"] == str(PIN["review_run_id"])
            and actual["independent_evidence_reviewer_head"] == PIN["review_head"],
            "Independent actual-diff acceptance or source/parent binding differs")
    require(actual["accepted_paths_sha256"] == PIN["metadata_sha256"]["paths.json"]
            and actual["accepted_context_sha256"] == PIN["metadata_sha256"]["context.json"]
            and actual["helper_output_paths_sha256"] == digest((OUTPUT / "paths.json").read_bytes())
            and actual["helper_output_context_sha256"] == digest((OUTPUT / "context.json").read_bytes()),
            "Independent report context/inventory binding differs")
    for field, path in (
        ("build_report_sha256", "blueprint/evidence/native-continuation-universal-build.json"),
        ("integration_report_sha256", "blueprint/evidence/native-continuation-universal-integration.json"),
        ("blueprint_build_log_sha256", "blueprint/evidence/native-continuation-universal/blueprint-build.log"),
        ("contract_review_sha256", "blueprint/evidence/native-continuation-universal-contract-review.json"),
        ("referee_sha256", "blueprint/evidence/native-continuation-universal-referee.md")):
        require(actual[field] == digest(checked_path(OUTPUT, path).read_bytes()),
                "Independent report current-file binding differs")
    paths = json.loads((OUTPUT / "paths.json").read_bytes())
    require(actual["helper_export_count"] == len(paths)
            and actual["publication_wrapper_path"] == REVIEW_PATH,
            "Independent report publication boundary differs")
    expected_rows = []
    for path in paths:
        payload = checked_path(OUTPUT, path).read_bytes()
        expected_rows.append({"path": path, "sha256": digest(payload), "git_blob": git_blob(payload)})
    require(actual["changed_files"] == expected_rows,
            "Independent report does not bind every exact exported file")
    require(actual["graph"]["only_changed_action"] == "continuation-analysis--universal-onto"
            and actual["graph"]["before"] == {"proved": 527, "open": 76, "conditional": 5}
            and actual["graph"]["after"] == {"proved": 528, "open": 75, "conditional": 5},
            "Independent report action transition differs")
    return actual

def integrate():
    check_execution()
    require(not os.environ.get("GH_TOKEN") and not os.environ.get("GITHUB_TOKEN"),
            "Builder step must not receive a GitHub token")
    require(not OUTPUT.exists() and not git("status", "--porcelain"),
            "Integration requires a clean exact checkout and fresh output")
    check_evidence_files()
    command = [sys.executable, str(HELPER), "--repo", str(TARGET),
               "--evidence-output", str(EVIDENCE), "--expected-head", PIN["target_head"],
               "--output", str(OUTPUT)]
    result = subprocess.run(command, stdout=subprocess.PIPE, stderr=subprocess.STDOUT,
                            timeout=360, env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1"))
    save(PUBLICATION / "integration.log", result.stdout)
    print(result.stdout.decode(errors="replace"), end="")
    require(result.returncode == 0 and b"CONTINUATION_BLUEPRINT_INTEGRATION_SUCCESS "
            in result.stdout, "Actual guarded integration failed")
    subprocess.run([sys.executable, str(CHECKER), "--repo", str(TARGET),
                    "--integration-output", str(OUTPUT), "--accepted-evidence", str(EVIDENCE),
                    "--helper", str(HELPER), "--report", str(PUBLICATION / "actual-diff.json")],
                   check=True, timeout=180,
                   env=dict(os.environ, PYTHONDONTWRITEBYTECODE="1"))
    validated_actual_report()
    after_paths = json.loads((OUTPUT / "paths.json").read_bytes())
    require(isinstance(after_paths, list) and after_paths == sorted(set(after_paths)),
            "Post-check output inventory differs")
    postcheck = {
        "execution": check_execution(),
        "actual_diff_sha256": digest((PUBLICATION / "actual-diff.json").read_bytes()),
        "integration_log_sha256": digest((PUBLICATION / "integration.log").read_bytes()),
        "context_sha256": digest((OUTPUT / "context.json").read_bytes()),
        "paths_sha256": digest((OUTPUT / "paths.json").read_bytes()),
        "files": {p: digest(checked_path(OUTPUT, p).read_bytes()) for p in after_paths}}
    save(PUBLICATION / "postcheck-pin.json", pretty(postcheck))
    print("CONTINUATION_ACTUAL_DIFF_VERIFIED")

def publish():
    execution = check_execution()
    current_provider = authenticate_execution(execution)
    check_evidence_files()
    checkpoint = json.loads((PUBLICATION / "postcheck-pin.json").read_bytes())
    require(checkpoint["execution"] == execution
            and checkpoint["actual_diff_sha256"] == digest((PUBLICATION / "actual-diff.json").read_bytes())
            and checkpoint["integration_log_sha256"] == digest((PUBLICATION / "integration.log").read_bytes())
            and checkpoint["context_sha256"] == digest((OUTPUT / "context.json").read_bytes())
            and checkpoint["paths_sha256"] == digest((OUTPUT / "paths.json").read_bytes()),
            "Post-check execution or metadata changed")
    preparation = json.loads((PUBLICATION / "preparation.json").read_bytes())
    require(preparation["execution"] == execution and preparation["status"] == "authenticated",
            "Execution changed between phases")
    require(api("git/ref/heads/" + PIN["proof_branch"])["object"]["sha"] == PIN["target_head"],
            "Proof branch moved before candidate publication")
    provider = authenticate_review()
    helper_module = importlib.util.spec_from_file_location("approved_integration", HELPER)
    helper = importlib.util.module_from_spec(helper_module)
    helper_module.loader.exec_module(helper)
    paths = json.loads((OUTPUT / "paths.json").read_bytes())
    require(isinstance(paths, list) and paths == sorted(set(paths)) and 25 <= len(paths) <= 80,
            "Invalid helper export inventory")
    allowed = set(helper.METADATA) | set(helper.RENDERED) | {r["path"] for r in PIN["evidence_files"]}
    require(set(paths) <= allowed and REVIEW_PATH not in paths, "Unexpected export path")
    require(set(paths) == set(checkpoint["files"]), "Post-check file inventory changed")
    context = json.loads((OUTPUT / "context.json").read_bytes())
    require(context["status"] == "accepted-blueprint-integration-candidate"
            and context["integration_head"] == PIN["target_head"]
            and context["proof_source_commit"] == PIN["proof_source_commit"]
            and context["integration_helper_sha256"] == PIN["helper_sha256"]
            and context["producer_run_id"] == PIN["producer_run_id"]
            and context["review_run_id"] == str(PIN["review_run_id"])
            and context["reviewer_head"] == PIN["review_head"]
            and context["status_counts"] == {"proved": 528, "open": 75, "conditional": 5},
            "Actual integration context differs")
    require(b"CONTINUATION_BLUEPRINT_INTEGRATION_SUCCESS "
            in (PUBLICATION / "integration.log").read_bytes(), "Successful execution log absent")
    actual = validated_actual_report()
    actual_raw = (PUBLICATION / "actual-diff.json").read_bytes()
    rows = []
    raw_files = {}
    for path in paths:
        source = checked_path(OUTPUT, path)
        require(source.is_file() and not source.is_symlink(), "Non-regular helper export")
        raw = source.read_bytes()
        require(raw == checked_path(TARGET, path).read_bytes()
                and digest(raw) == checkpoint["files"][path]
                and len(raw) <= 16 * 1024 * 1024, "Export differs from actual checked file")
        raw_files[path] = raw
        rows.append({"path": path, "bytes": len(raw), "sha256": digest(raw),
                     "git_blob": git_blob(raw)})
    require(sum(r["bytes"] for r in rows) <= 32 * 1024 * 1024, "Export total exceeds bound")
    require(subprocess.run(["git", "-C", str(TARGET), "cat-file", "-e",
                            PIN["target_head"] + ":" + REVIEW_PATH],
                           stdout=subprocess.DEVNULL, stderr=subprocess.DEVNULL).returncode != 0,
            "Publication-review path already exists")
    publication = {
        "schema": "native-continuation-universal-hosted-publication-review/v1",
        "status": "actual-integration-checked-candidate-awaiting-root-review",
        "parent_commit": PIN["target_head"], "parent_tree": PIN["target_tree"],
        "proof_source_commit": PIN["proof_source_commit"], "execution": execution,
        "current_workflow_provider": current_provider,
        "approved_helper": {"sha256": PIN["helper_sha256"], "git_blob": PIN["helper_blob"]},
        "accepted_review": {k: PIN[k] for k in
            ("review_run_id", "review_head", "review_tree", "artifact_id", "artifact_bytes",
             "artifact_sha256", "producer_run_id")},
        "actual_diff_review": actual,
        "actual_diff_report_sha256": digest(actual_raw),
        "helper_output_context": context, "helper_output_files": rows,
        "extra_path": REVIEW_PATH,
        "boundary": "The unchanged approved helper ran the actual ordinary blueprint builder. "
            "The independent post-helper verifier checked the actual output against the exact parent. "
            "This one additional bounded evidence record is outside the helper's export inventory. "
            "Only helper-exported bytes plus this record are proposed. No branch ref, pull request, "
            "or merge is changed by this job. Root review and explicit publication remain required."}
    publication_raw = pretty(publication)
    require(len(publication_raw) <= 256 * 1024, "Publication evidence exceeds bound")
    save(PUBLICATION / "publication-review.json", publication_raw)
    raw_files[REVIEW_PATH] = publication_raw
    index = ROOT / "publication.index"
    require(not index.exists(), "Temporary publication index already exists")
    environment = dict(os.environ, GIT_INDEX_FILE=str(index))
    git("read-tree", PIN["target_head"], env=environment)
    elements = []
    for path, raw in sorted(raw_files.items()):
        blob = git_blob(raw)
        local_blob = git("hash-object", "-w", "--stdin", data=raw)
        require(local_blob == blob, "Local blob binding differs")
        git("update-index", "--add", "--cacheinfo", "100644", blob, path, env=environment)
        elements.append({"path": path, "mode": "100644", "type": "blob", "sha": blob})
    expected_tree = git("write-tree", env=environment)
    require(re.fullmatch("[0-9a-f]{40}", expected_tree) is not None, "Invalid candidate tree")
    before_diff = set(git("diff-tree", "--no-commit-id", "--name-only", "-r",
                          PIN["target_head"], expected_tree).splitlines())
    require(before_diff == set(raw_files), "Candidate tree delta differs from exact exports")
    uploaded = set()
    for item in elements:
        if item["sha"] in uploaded:
            continue
        response = api("git/blobs", {"content": base64.b64encode(raw_files[item["path"]]).decode(),
                                     "encoding": "base64"})
        require(response["sha"] == item["sha"], "Remote blob binding differs")
        uploaded.add(item["sha"])
    tree = api("git/trees", {"base_tree": PIN["target_tree"], "tree": elements})
    require(tree["sha"] == expected_tree, "Remote tree differs from exact local tree")
    commit = api("git/commits", {
        "message": "Accept original continuation universal surjectivity with checked evidence\n\n"
                   "Run the unchanged guarded integration and ordinary blueprint builder; retain "
                   "the original action, selected witnesses, peer work and frozen layout. "
                   "Candidate object only: this job moves no branch ref.",
        "tree": expected_tree, "parents": [PIN["target_head"]],
        "author": {"name": "github-actions[bot]",
                   "email": "41898282+github-actions[bot]@users.noreply.github.com"}})
    require(re.fullmatch("[0-9a-f]{40}", commit["sha"]) is not None, "Invalid candidate commit")
    checked = api("git/commits/" + commit["sha"])
    require(checked["sha"] == commit["sha"] and checked["tree"]["sha"] == expected_tree
            and [p["sha"] for p in checked["parents"]] == [PIN["target_head"]],
            "Candidate read-back differs")
    summary = {"schema": "continuation-universal-hosted-candidate/v1",
               "status": "unreferenced-candidate-ready-for-root-review",
               "candidate_commit": commit["sha"], "candidate_tree": expected_tree,
               "parent": PIN["target_head"], "helper_paths": len(paths),
               "total_changed_paths": len(raw_files), "publication_review": REVIEW_PATH,
               "publication_review_sha256": digest(publication_raw),
               "actual_diff_sha256": digest(actual_raw), "execution": execution,
               "no_refs_or_prs_modified": True}
    save(PUBLICATION / "candidate-summary.json", pretty(summary))
    with open(os.environ["GITHUB_OUTPUT"], "a", encoding="utf-8") as step_output:
        step_output.write("candidate_commit=" + commit["sha"] + "\n")
        step_output.write("candidate_tree=" + expected_tree + "\n")
    print("CONTINUATION_INTEGRATION_CANDIDATE " + json.dumps(summary, sort_keys=True))

if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("phase", choices=("prepare", "integrate", "publish"))
    ARGS = parser.parse_args()
    {"prepare": prepare, "integrate": integrate, "publish": publish}[ARGS.phase]()
