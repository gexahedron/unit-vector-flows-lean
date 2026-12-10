#!/usr/bin/env python3
"""Run the accepted 5b52 publisher, then export exactly twelve immutable blobs.

An incomplete or disabled request is rejected before publisher execution or
network access. Preparation has no GitHub token. Export verifies every sealed
byte again and can only POST full Git blobs in the fixed public repository.
No commit, tree, ref, status, pull request or workflow is created or changed.
This controller supplies no mathematical acceptance and never executes Lean.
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
import sys

REPOSITORY = "gexahedron/unit-vector-flows-lean"
BRANCH = "codex/continuation-energy-blueprint-publication-20261210-5b52"
SELF = "tools/lean/continuation_energy_convergence_publication_export_5b52.py"
WORKFLOW = ".github/workflows/continuation-energy-blueprint-publication-5b52.yml"
REQUEST = "ci/lean/continuation-energy-convergence-publication-5b52.json"
PUBLISHER = "tools/lean/continuation_energy_convergence_publish_5b52.py"
PUBLISHER_SHA256 = "1ac1814544cdb1380530e28f30e0d98d819acf5f40aa1310b06067226988ade9"
ACTION = "continuation-maps--breaking-energy-convergence"
ORIGINAL = "2005a4707e96693fc2f293dfa4d7a6bcbc46ea46f89f0eff28ece45410d1e10e"
EVIDENCE_PREFIX = "blueprint/evidence/continuation-energy-convergence-5b52/"
DIRECTORY = "continuation-energy-publication-5b52"
REQUEST_SCHEMA = "continuation-energy-convergence-publication-request-5b52/v1"
INVENTORY_SCHEMA = "continuation-energy-convergence-publication-export-plan-5b52/v1"
RECEIPT_SCHEMA = "continuation-energy-convergence-publication-export-receipt-5b52/v1"
CHANGED = (
    "blueprint/milestones.json", "blueprint/atomic/catalogue.json",
    "blueprint/evidence/complete-source-audit.json", "blueprint/frozen.json",
    "blueprint/frozen_layout.json", "blueprint/frozen.lock.json",
    "blueprint/index.html", "blueprint/dependency_graph.svg",
)
OWNED = ("original-action.json", "structural-revision.json", "publication.json", "build.log")
NEEDS = [
    "continuation-maps--breaking-coherent-corrections",
    "continuation-maps--breaking-physical-equation",
]
MAX_REQUEST = 1024**2
MAX_JSON = 8 * 1024**2
MAX_FILE = 64 * 1024**2
MAX_TOTAL = 128 * 1024**2


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def encoded(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def unique(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON key")
        result[key] = value
    return result


def decode(raw):
    return json.loads(raw, object_pairs_hook=unique,
                      parse_constant=lambda value: (_ for _ in ()).throw(ValueError("Nonfinite JSON")))


def hex_hash(value, length=64):
    return isinstance(value, str) and re.fullmatch("[0-9a-f]{" + str(length) + "}", value) is not None \
        and value != "0" * length


def relative(name):
    require(isinstance(name, str) and name and "\\" not in name and "\0" not in name,
            "Invalid repository-relative path")
    path = PurePosixPath(name)
    require(not path.is_absolute() and ".." not in path.parts and path.as_posix() == name
            and name != ".", "Unsafe repository-relative path")
    return name


def plain_file(root, name, limit):
    path = root / relative(name)
    require(path.resolve().is_relative_to(root.resolve()), "File escapes its declared directory")
    for entry in (path, *path.parents):
        require(not entry.is_symlink(), "Symbolic links are not accepted")
        if entry == root:
            break
    require(path.is_file() and stat.S_ISREG(path.stat().st_mode)
            and path.stat().st_size <= limit, "Missing, nonregular or oversized file: " + name)
    return path


def record(raw):
    return {"bytes": len(raw), "sha256": sha(raw),
            "git_blob_sha1": hashlib.sha1(
                b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def git(repo, *arguments):
    return subprocess.check_output(["git", *arguments], cwd=repo, stderr=subprocess.PIPE)


def tree_record(repo, commit, name):
    raw = git(repo, "ls-tree", "-z", commit, "--", relative(name))
    rows = [entry for entry in raw.split(b"\0") if entry]
    require(len(rows) == 1, "Tracked file is absent or ambiguous: " + name)
    header, actual = rows[0].split(b"\t", 1)
    mode, kind, oid = header.decode().split()
    require(actual.decode() == name and mode == "100644" and kind == "blob"
            and hex_hash(oid, 40), "Tracked file has an unexpected kind or mode: " + name)
    return {"mode": mode, "kind": kind, "git_blob_sha1": oid}


def tracked(repo, commit, name, digest=None, limit=MAX_JSON):
    entry = tree_record(repo, commit, name)
    path = plain_file(repo, name, limit)
    raw = path.read_bytes()
    require(raw == git(repo, "show", commit + ":" + name)
            and record(raw)["git_blob_sha1"] == entry["git_blob_sha1"],
            "Working file differs from the exact committed object: " + name)
    require(digest is None or sha(raw) == digest, "Reviewed file hash differs: " + name)
    return raw


def request_template():
    """This disabled placeholder is unusable for either preparation or export."""
    return {
        "schema": REQUEST_SCHEMA, "enabled": False, "repository": REPOSITORY,
        "branch": BRANCH, "action": ACTION, "pr_number": 195,
        "controller_parent": None, "helper_sha256": None, "workflow_sha256": None,
        "publisher_sha256": PUBLISHER_SHA256,
        "verification": {"path": None, "sha256": None},
        "acceptance": {"path": None, "sha256": None},
        "proof_head": None, "checked_source": None, "checked_base": None,
        "run_id": None, "attempt": None, "artifact_id": None,
        "artifact_zip_sha256": None, "artifact_tar_sha256": None,
        "output": None,
    }


def request_guard(repo):
    raw = plain_file(repo, REQUEST, MAX_REQUEST).read_bytes()
    request = decode(raw)
    require(isinstance(request, dict) and set(request) == set(request_template())
            and request.get("enabled") is True, "Complete independently reviewed enabled request is required")
    fixed = {"schema": REQUEST_SCHEMA, "repository": REPOSITORY, "branch": BRANCH,
             "action": ACTION, "pr_number": 195, "publisher_sha256": PUBLISHER_SHA256}
    require(all(type(request[key]) is type(value) and request[key] == value
                for key, value in fixed.items()), "Publication request scope differs")
    for key in ("controller_parent", "proof_head", "checked_source", "checked_base"):
        require(hex_hash(request[key], 40), "Exact immutable commit is required: " + key)
    for key in ("helper_sha256", "workflow_sha256", "artifact_zip_sha256", "artifact_tar_sha256"):
        require(hex_hash(request[key]), "Exact reviewed checksum is required: " + key)
    for key in ("run_id", "attempt", "artifact_id"):
        require(type(request[key]) is int and request[key] > 0, "Exact positive identity is required: " + key)
    require(len({request[key] for key in ("proof_head", "checked_source", "checked_base")}) == 3,
            "Checked integration and its two parents must remain distinct")
    for key in ("verification", "acceptance"):
        row = request[key]
        require(isinstance(row, dict) and set(row) == {"path", "sha256"} and hex_hash(row["sha256"]),
                "Exact accepted file binding is required: " + key)
        name = relative(row["path"])
        require(name.startswith(EVIDENCE_PREFIX) and name.endswith(".json"),
                "Accepted files must be in the owned durable evidence directory")
    output = relative(request["output"])
    require(re.fullmatch(re.escape(EVIDENCE_PREFIX) + r"[A-Za-z0-9][A-Za-z0-9._-]*", output)
            is not None, "Output must be one new owned evidence subdirectory")
    require(request["verification"]["path"] != request["acceptance"]["path"]
            and all(not request[key]["path"].startswith(output + "/")
                    for key in ("verification", "acceptance")),
            "Accepted inputs cannot be generated publication outputs")
    return request


def changed_paths(repo):
    require(not git(repo, "diff", "--cached", "--name-only", "-z"),
            "The controller may not stage files")
    changed = {p.decode() for p in git(repo, "diff", "--name-only", "--no-renames", "-z",
                                      "HEAD", "--").split(b"\0") if p}
    untracked = {p.decode() for p in git(repo, "ls-files", "--others", "--exclude-standard",
                                        "-z").split(b"\0") if p}
    ignored = {p.decode() for p in git(repo, "ls-files", "--others", "--ignored",
                                      "--exclude-standard", "-z").split(b"\0") if p}
    require(not ignored, "Ignored working files are outside the clean publication scope")
    return changed | untracked


def refs_digest(repo):
    return sha(git(repo, "for-each-ref", "--format=%(refname)%00%(objectname)"))


def context_guard(repo, request):
    head = git(repo, "rev-parse", "HEAD").decode().strip()
    require(hex_hash(head, 40), "Invalid current Git commit")
    expected = {
        "GITHUB_ACTIONS": "true", "GITHUB_REPOSITORY": REPOSITORY, "GITHUB_EVENT_NAME": "push",
        "GITHUB_REF": "refs/heads/" + BRANCH, "GITHUB_SHA": head, "GITHUB_WORKFLOW_SHA": head,
        "GITHUB_WORKFLOW_REF": REPOSITORY + "/" + WORKFLOW + "@refs/heads/" + BRANCH,
    }
    require(all(os.environ.get(key) == value for key, value in expected.items()),
            "Controller is outside its exact isolated hosted context")
    for key in ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT"):
        require(re.fullmatch(r"[1-9][0-9]*", os.environ.get(key, "")) is not None,
                "Hosted controller run identity is absent")
    require(Path(__file__).resolve() == repo / SELF, "Run the exact tracked controller")
    parent = request["controller_parent"]
    require(git(repo, "rev-list", "--parents", "-n", "1", head).decode().split() == [head, parent],
            "Activation must have the exact single reviewed controller parent")
    changes = git(repo, "diff-tree", "--no-commit-id", "--name-status", "--no-renames",
                  "-r", "-z", parent, head).split(b"\0")
    require(changes[-1] == b"" and len(changes) % 2 == 1, "Malformed activation diff")
    statuses, names = changes[:-1:2], [raw.decode() for raw in changes[1:-1:2]]
    require(all(status in (b"A", b"M") for status in statuses)
            and len(names) == len(set(names)) and REQUEST in names
            and set(names) <= {REQUEST, SELF, WORKFLOW},
            "Activation changed paths outside the three isolated controller files")
    controls = {}
    for name, digest in ((REQUEST, None), (SELF, request["helper_sha256"]),
                         (WORKFLOW, request["workflow_sha256"]), (PUBLISHER, PUBLISHER_SHA256)):
        controls[name] = record(tracked(repo, head, name, digest))
    require(tree_record(repo, parent, PUBLISHER) == tree_record(repo, head, PUBLISHER),
            "The independently reviewed publisher must already exist in the controller parent")
    inputs = {}
    for key in ("verification", "acceptance"):
        row = request[key]
        raw = tracked(repo, head, row["path"], row["sha256"])
        require(tree_record(repo, parent, row["path"]) == tree_record(repo, head, row["path"]),
                "Accepted evidence and contract must predate activation")
        inputs[key] = decode(raw)
    verification, acceptance = inputs["verification"], inputs["acceptance"]
    require(verification.get("schema") == "continuation-energy-convergence-evidence-verification-5b52/v1"
            and verification.get("status") == "evidence-verified-review-required"
            and verification.get("mathematical_acceptance") is False,
            "Exact successful mechanical evidence is missing")
    require(acceptance.get("schema") == "continuation-energy-convergence-original-contract-acceptance-5b52/v1"
            and acceptance.get("result") == "accepted" and acceptance.get("mathematical_acceptance") is True
            and acceptance.get("independent_review") is True and acceptance.get("status") == "conditional"
            and acceptance.get("verification") == request["verification"]
            and acceptance.get("publisher_sha256") == PUBLISHER_SHA256,
            "The separately accepted mathematical contract is missing")
    for key, requested in (("proof_head", "proof_head"), ("source_commit", "checked_source"),
                           ("integration_base", "checked_base")):
        require(verification.get(key) == acceptance.get(key) == request[requested],
                "Accepted proof/source identity differs: " + key)
    require(verification.get("action") == acceptance.get("action") == ACTION
            and acceptance.get("original_action_sha256") == ORIGINAL
            and acceptance.get("remaining_prerequisites") == NEEDS,
            "Accepted original action or honest remaining suppliers differ")
    run, artifact = verification.get("official_run", {}), verification.get("artifact", {})
    require(run.get("id") == request["run_id"] and run.get("attempt") == request["attempt"]
            and artifact.get("id") == request["artifact_id"]
            and artifact.get("zip_sha256") == request["artifact_zip_sha256"]
            and artifact.get("inner_tar_sha256") == request["artifact_tar_sha256"]
            and acceptance.get("official_run") == run and acceptance.get("artifact") == artifact,
            "Accepted original run/artifact identity differs")
    # No implicit network fetch. The accepted merge must already be present in this full checkout.
    git(repo, "cat-file", "-e", request["checked_source"] + "^{commit}")
    require(git(repo, "rev-list", "--parents", "-n", "1", request["checked_source"]).decode().split()
            == [request["checked_source"], request["checked_base"], request["proof_head"]],
            "Accepted checked source is not its original exact two-parent integration")
    git(repo, "merge-base", "--is-ancestor", request["proof_head"], parent)
    return {
        "head": head, "tree": git(repo, "rev-parse", "HEAD^{tree}").decode().strip(),
        "controller_parent": parent,
        "controller_parent_tree": git(repo, "rev-parse", parent + "^{tree}").decode().strip(),
        "activation_paths": sorted(names), "control_files": controls,
        "refs_sha256": refs_digest(repo),
        "run": {key: os.environ[key] for key in
                ("GITHUB_RUN_ID", "GITHUB_RUN_ATTEMPT", "GITHUB_SHA", "GITHUB_WORKFLOW_SHA",
                 "GITHUB_WORKFLOW_REF", "GITHUB_REF", "GITHUB_EVENT_NAME", "GITHUB_REPOSITORY")},
    }


def workspace(repo, create=False):
    raw = os.environ.get("RUNNER_TEMP", "")
    require(raw and Path(raw).is_absolute(), "Hosted temporary directory is absent")
    root = Path(raw)
    require(root.is_dir() and not root.is_symlink()
            and not root.resolve().is_relative_to(repo), "Temporary evidence must remain outside the checkout")
    name = DIRECTORY + "-" + os.environ["GITHUB_RUN_ID"] + "-" + os.environ["GITHUB_RUN_ATTEMPT"]
    result = root / name
    if create:
        result.mkdir(mode=0o700, exist_ok=False)
    require(result.is_dir() and not result.is_symlink(), "Controller evidence directory is absent or linked")
    return result


def write_new(directory, name, value):
    raw = value if isinstance(value, bytes) else encoded(value)
    require(len(raw) <= MAX_JSON, "Controller receipt/log exceeds its fixed bound")
    with (directory / name).open("xb") as stream:
        stream.write(raw)


def payload_paths(request):
    paths = set(CHANGED) | {request["output"] + "/" + name for name in OWNED}
    require(len(paths) == 12, "Publication export inventory must contain exactly twelve paths")
    return paths


def file_record(path):
    size = path.stat().st_size
    require(size <= MAX_FILE, "Publication file exceeds the 64 MiB whole-blob bound")
    h, g = hashlib.sha256(), hashlib.sha1()
    g.update(b"blob " + str(size).encode() + b"\0")
    total = 0
    with path.open("rb") as stream:
        while raw := stream.read(1024**2):
            total += len(raw)
            require(total <= size, "Publication file grew while sealing")
            h.update(raw)
            g.update(raw)
    require(total == size and path.stat().st_size == size, "Publication file changed while sealing")
    return {"mode": "100644", "bytes": size, "sha256": h.hexdigest(),
            "git_blob_sha1": g.hexdigest(), "encoding": "one-complete-git-blob"}


def inspect_outputs(repo, request, context, directory):
    expected = payload_paths(request)
    require(git(repo, "rev-parse", "HEAD").decode().strip() == context["head"]
            and refs_digest(repo) == context["refs_sha256"], "Git identity or a ref changed")
    require(changed_paths(repo) == expected, "Complete working-tree diff is not the exact twelve outputs")
    files, total = {}, 0
    for name in sorted(expected):
        path = plain_file(repo, name, MAX_FILE)
        require(path.stat().st_mode & 0o111 == 0, "Publication output became executable")
        files[name] = file_record(path)
        total += files[name]["bytes"]
        if name in CHANGED:
            tree_record(repo, context["head"], name)
    require(total <= MAX_TOTAL, "Complete publication exceeds the 128 MiB export bound")
    report_name = request["output"] + "/publication.json"
    report = decode(plain_file(repo, report_name, MAX_JSON).read_bytes())
    summary_raw = plain_file(directory, "publisher.stdout", MAX_JSON).read_bytes()
    summary = decode(summary_raw)
    expected_summary = {
        "result": "target-only-conditional-publication-verified", "action": ACTION,
        "metadata_base": context["head"], "report": report_name,
        "report_sha256": files[report_name]["sha256"], "changed_paths": sorted(expected),
    }
    require(summary == expected_summary, "Publisher did not report the exact bounded output set")
    require(report.get("schema") == "continuation-energy-convergence-publication-5b52/v1"
            and report.get("result") == summary["result"] and report.get("action") == ACTION
            and report.get("original_action_sha256") == ORIGINAL
            and report.get("metadata_base") == context["head"]
            and report.get("proof_head") == request["proof_head"]
            and report.get("checked_source_commit") == request["checked_source"]
            and report.get("integration_base") == request["checked_base"]
            and report.get("verification") == request["verification"]
            and report.get("independent_acceptance") == request["acceptance"]
            and report.get("publisher_sha256") == PUBLISHER_SHA256
            and report.get("needs_after") == NEEDS,
            "Publisher report is not bound to the exact accepted original-state contract")
    for key in ("peer_catalogue_and_source_audit_records_byte_identical",
                "frozen_node_positions_surviving_arrow_subtrees_and_viewport_preserved",
                "original_statement_assumptions_and_selection_quantifiers_preserved",
                "rendered_peer_records_nodes_and_surviving_arrows_identical"):
        require(report.get(key) is True, "Publisher invariance assertion is absent: " + key)
    require(report.get("global_conjecture_or_unfinished_supplier_promoted") is False
            and report.get("remote_operations") == {"commits": 0, "refs": 0, "pushes": 0, "workflow_runs": 0},
            "Publisher exceeded its reviewed publication scope")
    normal = report.get("normal_builder", {})
    require(normal.get("command") == [sys.executable, "-B", "blueprint/build.py"]
            and normal.get("exit_code") == 0 and normal.get("freeze_or_relayout_invoked") is False,
            "The unchanged ordinary blueprint builder did not succeed")
    require(report.get("changed_files_sha256") == {name: files[name]["sha256"] for name in CHANGED}
            and report.get("new_evidence_sha256") == {
                name: files[request["output"] + "/" + name]["sha256"]
                for name in OWNED if name != "publication.json"},
            "Published output hashes differ from the publisher's own complete report")
    return {
        "schema": INVENTORY_SCHEMA, "status": "publisher-verified-twelve-files-sealed",
        "mathematical_acceptance_asserted_by_exporter": False, "publication_candidate_only": True,
        "repository": REPOSITORY, "action": ACTION, "request": request, "controller": context,
        "publisher_summary": summary, "publication_report": record(
            plain_file(repo, report_name, MAX_JSON).read_bytes()),
        "publisher_stdout": record(summary_raw),
        "publisher_stderr": record(plain_file(directory, "publisher.stderr", MAX_JSON).read_bytes()),
        "files": files, "file_count": 12, "total_bytes": total,
        "limits": {"whole_blob_bytes": MAX_FILE, "total_bytes": MAX_TOTAL, "files": 12},
        "remote_operations": {"git_blobs_created": 0, "trees_created": 0, "commits_created": 0,
                              "refs_changed": 0, "pull_requests_created": 0, "status_updates": 0},
    }


def prepare(repo, request, context):
    require(not any(os.environ.get(key) for key in ("GH_TOKEN", "GITHUB_TOKEN",
                    "GH_ENTERPRISE_TOKEN", "GITHUB_ENTERPRISE_TOKEN")),
            "Publisher preparation must run without GitHub token environment variables")
    require(not changed_paths(repo), "Publisher preparation requires a completely clean checkout")
    output = repo / request["output"]
    require(not output.exists(), "Publication output directory must be new")
    directory = workspace(repo, create=True)
    env = dict(os.environ, PYTHONDONTWRITEBYTECODE="1", GIT_TERMINAL_PROMPT="0")
    command = [sys.executable, "-B", PUBLISHER, "--repo", str(repo),
               "--metadata-base", context["head"],
               "--verification", request["verification"]["path"],
               "--verification-sha256", request["verification"]["sha256"],
               "--acceptance", request["acceptance"]["path"],
               "--acceptance-sha256", request["acceptance"]["sha256"],
               "--output", request["output"], "--apply"]
    with (directory / "publisher.stdout").open("xb") as out, (directory / "publisher.stderr").open("xb") as err:
        result = subprocess.run(command, cwd=repo, env=env, stdout=out, stderr=err,
                                timeout=600, check=False)
    require(result.returncode == 0, "Reviewed publisher rejected the exact request; see its bounded local diagnostics")
    require(context_guard(repo, request) == context, "Controller inputs changed during publisher execution")
    inventory = inspect_outputs(repo, request, context, directory)
    write_new(directory, "sealed-inventory.json", inventory)
    write_new(directory, "publisher-report.json",
              plain_file(repo, request["output"] + "/publication.json", MAX_JSON).read_bytes())
    print(json.dumps({"schema": INVENTORY_SCHEMA, "status": inventory["status"],
                      "head": context["head"], "files": 12, "total_bytes": inventory["total_bytes"],
                      "inventory_sha256": sha(encoded(inventory)), "git_blobs_created": 0}, sort_keys=True))


def export(repo, request, context):
    directory = workspace(repo)
    sealed_raw = plain_file(directory, "sealed-inventory.json", MAX_JSON).read_bytes()
    sealed = decode(sealed_raw)
    current = inspect_outputs(repo, request, context, directory)
    require(current == sealed and encoded(sealed) == sealed_raw,
            "Complete presealed publication inventory changed")
    require(os.environ.get("GH_TOKEN") and not os.environ.get("GITHUB_TOKEN"),
            "Only the final export step may receive its explicit scoped GH_TOKEN")
    receipt = {
        "schema": RECEIPT_SCHEMA, "status": "incomplete-immutable-blob-export",
        "mathematical_acceptance_asserted_by_exporter": False, "publication_candidate_only": True,
        "repository": REPOSITORY, "action": ACTION, "controller": context,
        "request": request, "sealed_inventory_sha256": sha(sealed_raw),
        "publication_report": sealed["publication_report"],
        "independent_acceptance": request["acceptance"], "verification": request["verification"],
        "file_count": 12, "total_bytes": sealed["total_bytes"], "files": {},
        "limits": sealed["limits"],
        "remote_operations": {"git_blobs_created": 0, "trees_created": 0, "commits_created": 0,
                              "refs_changed": 0, "pull_requests_created": 0, "status_updates": 0},
        "attachment_requirement": "Root must independently review this complete receipt and attach exactly these bytes at these paths to the exact metadata-base parent; this worker creates no durable commit or publication status.",
    }
    progress = directory / "export-progress.json"
    progress.write_bytes(encoded(receipt))
    for name, expected in sealed["files"].items():
        require(context_guard(repo, request) == context
                and changed_paths(repo) == payload_paths(request),
                "Controller or working-tree scope changed before blob creation")
        raw = plain_file(repo, name, MAX_FILE).read_bytes()
        require(record(raw) == {key: expected[key] for key in ("bytes", "sha256", "git_blob_sha1")},
                "Sealed publication file changed before blob creation")
        body = json.dumps({"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")}).encode()
        result = subprocess.run(
            ["gh", "api", "--hostname", "github.com", "--method", "POST",
             "repos/" + REPOSITORY + "/git/blobs", "--input", "-"],
            cwd=repo, input=body, stdout=subprocess.PIPE, stderr=subprocess.PIPE,
            timeout=180, check=False)
        require(result.returncode == 0 and len(result.stdout) <= MAX_REQUEST,
                "Immutable Git blob creation failed; earlier unreferenced blobs remain in the progress receipt")
        response = decode(result.stdout)
        require(response.get("sha") == expected["git_blob_sha1"],
                "GitHub returned a different content-addressed blob identity")
        receipt["files"][name] = {**expected, "returned_git_blob_sha1": response["sha"]}
        receipt["remote_operations"]["git_blobs_created"] += 1
        progress.write_bytes(encoded(receipt))
    require(context_guard(repo, request) == context
            and inspect_outputs(repo, request, context, directory) == sealed
            and len(receipt["files"]) == receipt["remote_operations"]["git_blobs_created"] == 12,
            "Complete output or control inventory changed during export")
    receipt["status"] = "publisher-verified-twelve-unreferenced-blobs-created"
    write_new(directory, "export-receipt.json", receipt)
    print("CONTINUATION_ENERGY_PUBLICATION_BLOBS_5B52 " + json.dumps(receipt, sort_keys=True), flush=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--request-template", action="store_true")
    group.add_argument("--prepare", action="store_true")
    group.add_argument("--export", action="store_true")
    args = parser.parse_args()
    if args.request_template:
        print(encoded(request_template()).decode(), end="")
        return
    repo = Path.cwd().resolve()
    request = request_guard(repo)
    require(args.prepare or args.export, "Select explicit preparation or immutable-blob export")
    context = context_guard(repo, request)
    if args.prepare:
        prepare(repo, request, context)
    else:
        export(repo, request, context)


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, TypeError, OSError, subprocess.SubprocessError, UnicodeError) as error:
        print(json.dumps({"schema": RECEIPT_SCHEMA, "status": "rejected-no-publication-acceptance",
                          "mathematical_acceptance_asserted_by_exporter": False,
                          "reason": str(error)}, ensure_ascii=False), file=sys.stderr)
        sys.exit(1)
