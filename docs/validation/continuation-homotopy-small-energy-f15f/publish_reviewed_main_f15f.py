#!/usr/bin/env python3
"""Publish only the already accepted homotopy action through non-force Git updates.

All proof acceptance is historical S2 acceptance. This step performs automatic
runtime publication checks; independent postpublication review is separate.
The only ref targets are the fixed PR232 branch and main. An unexpected ref,
failed check, ancestry race or protection rejection stops publication.
"""
from __future__ import annotations

import base64
import hashlib
import importlib.util
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile

REPOSITORY = "gexahedron/unit-vector-flows-lean"
PROVIDER_BRANCH = "codex/homotopy-small-energy-render-20261210-f15f"
TOPIC_BRANCH = "codex/homotopy-small-energy-20261210-f15f"
EXPECTED_TOPIC_HEAD = "f91ee517f8e10a2ea71ac6798328e7032e81d47d"
PR_NUMBER = 232
PROOF_SOURCE = "0993efcbd2c0ee1918477c676b6c6db4fd7bb5b6"
PREFIX = "docs/validation/continuation-homotopy-small-energy-f15f/"
PACKET = PREFIX + "accepted-s2/"
UPLOADER = PREFIX + "publish_unreferenced_blobs_f15f.py"
UPLOADER_SHA256 = "c40ac0cfd40a721636f08a5ae38995aa22449ea5930b68f59c7f2d6da7af8db6"
DECISION = PACKET + "render/automatic-publication-checks.json"
TRANSPORT = PACKET + "render/blob-transport.json"
OWN_PREFIXES = ("JainFirst/Unconditional/ContinuationHomotopySmallEnergy/",
                PREFIX, "docs/validation/homotopy-small-energy-20261210-f15f/")
OWN_FILES = {
    ".github/workflows/homotopy-small-energy-blueprint-f15f.yml",
    ".github/workflows/homotopy-small-energy-object-upload-f15f.yml",
    "ci/lean/contributions/continuation-homotopy-small-energy-20261210-f15f.json",
    "tools/lean/continuation_homotopy_small_energy_audit_f15f.py",
}
ROOT = Path(__file__).resolve().parents[3]
RESULT_DIR = ROOT / ".homotopy-atomic-publication-f15f"


def require(condition, message):
    if not condition:
        raise ValueError(message)


def encode(value):
    return (json.dumps(value, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()


def fingerprint(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def read(root, name):
    rel = Path(name)
    require(not rel.is_absolute() and ".." not in rel.parts and rel.as_posix() == name
            and not any(c in name for c in "\n\r\t\0"), "Invalid fixed publication path")
    path = root / rel
    require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(root),
            "Missing or redirected publication file: " + name)
    return path.read_bytes()


def git(*args, data=None, extra_env=None):
    env = os.environ.copy()
    if extra_env:
        env.update(extra_env)
    return subprocess.check_output(["git", *args], cwd=ROOT, input=data, env=env)


def own(path):
    return path in OWN_FILES or path.startswith(OWN_PREFIXES)


def tree(commit):
    result = {}
    for entry in git("ls-tree", "-r", "-z", commit).split(b"\0"):
        if entry:
            info, path = entry.split(b"\t", 1)
            mode, kind, oid = info.decode().split()
            result[path.decode()] = {"mode": mode, "type": kind, "sha": oid}
    return result


def api(method, resource, payload=None):
    reads = {"git/ref/heads/main", "git/ref/heads/" + TOPIC_BRANCH, "pulls/232"}
    writes = {("POST", "git/blobs"), ("POST", "git/trees"), ("POST", "git/commits"),
              ("PATCH", "git/refs/heads/" + TOPIC_BRANCH), ("PATCH", "git/refs/heads/main")}
    allowed_read = (resource in reads or
                    re.fullmatch(r"git/commits/[a-f0-9]{40}", resource) is not None)
    require((method == "GET" and allowed_read and payload is None)
            or (method, resource) in writes, "Unreviewed network operation")
    args = ["gh", "api", "--method", method, "repos/" + REPOSITORY + "/" + resource]
    data = None
    if payload is not None:
        args += ["--input", "-"]
        data = json.dumps(payload).encode()
    completed = subprocess.run(args, input=data, stdout=subprocess.PIPE,
                               stderr=subprocess.PIPE, check=False)
    if completed.returncode:
        # The token is passed only through the environment and never included
        # in arguments, records, diagnostic output or repository files.
        detail = completed.stderr.decode("utf-8", errors="replace")[:16000]
        raise RuntimeError(f"GitHub rejected {method} {resource}: {detail}")
    return json.loads(completed.stdout)


def ref(branch):
    record = api("GET", "git/ref/heads/" + branch)
    require(record["ref"] == "refs/heads/" + branch and record["object"]["type"] == "commit",
            "Unexpected branch-ref kind")
    value = record["object"]["sha"]
    require(re.fullmatch(r"[a-f0-9]{40}", value), "Invalid branch-ref SHA")
    return value


def check_refs(live):
    current_main, current_topic = ref("main"), ref(TOPIC_BRANCH)
    require(current_main == live, "Main advanced after the qualified snapshot; do not overwrite peers")
    require(current_topic == EXPECTED_TOPIC_HEAD, "Original PR branch expected-head check failed")
    pr = api("GET", "pulls/232")
    require(pr["number"] == PR_NUMBER and pr["state"] == "open" and not pr["merged"]
            and pr["head"]["ref"] == TOPIC_BRANCH and pr["head"]["sha"] == current_topic
            and pr["head"]["repo"]["full_name"] == REPOSITORY
            and pr["base"]["ref"] == "main" and pr["base"]["repo"]["full_name"] == REPOSITORY,
            "The fixed original PR has another source, target or state")
    # PR.base.sha is intentionally not used: GitHub's PR snapshot may lag
    # the authoritative git/ref/heads/main value checked above.
    return {"main": current_main, "topic": current_topic, "pr": PR_NUMBER,
            "pr_draft_before": pr["draft"]}


def store_blob(raw):
    expected = fingerprint(raw)["git_blob_sha1"]
    result = api("POST", "git/blobs",
                 {"encoding": "base64", "content": base64.b64encode(raw).decode()})
    require(result["sha"] == expected, "GitHub stored another blob")
    return expected


def save_result(result):
    RESULT_DIR.mkdir(exist_ok=True)
    (RESULT_DIR / "publication-result.json").write_bytes(encode(result))


def main():
    require(__debug__, "Run without Python optimization")
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
            and os.environ.get("GITHUB_EVENT_NAME") == "push"
            and os.environ.get("GITHUB_REF") == "refs/heads/" + PROVIDER_BRANCH,
            "Publisher is outside its fixed repository/support-branch push")
    provider = git("rev-parse", "HEAD").decode().strip()
    require(provider == os.environ.get("GITHUB_SHA") == os.environ.get("GITHUB_WORKFLOW_SHA"),
            "Workflow, checkout and publisher source identities differ")
    require(not git("status", "--porcelain", "--untracked-files=no").strip(),
            "Provider source checkout is not clean")
    require(not RESULT_DIR.exists(), "Refusing an existing publication-result directory")
    uploader_raw = read(ROOT, UPLOADER)
    require(fingerprint(uploader_raw)["sha256"] == UPLOADER_SHA256,
            "Frozen runtime output validator changed")
    spec = importlib.util.spec_from_file_location("f15f_frozen_output_validator", ROOT / UPLOADER)
    require(spec is not None and spec.loader is not None, "Missing frozen validator")
    validator = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(validator)
    files = validator.prepare_render(ROOT / ".homotopy-blueprint-f15f", provider)
    require(len(files) == 17, "Wrong actual publication-object inventory")
    transport_raw = read(ROOT, ".homotopy-render-blobs/blob-transport.json")
    transport = validator.decode(transport_raw)
    require(transport["files"] == {p: fingerprint(raw) for p, raw in sorted(files.items())}
            and transport["mode"] == "render" and transport["check_only"] is False
            and transport["producer_commit"] == provider and transport["proof_source_commit"] == PROOF_SOURCE
            and transport["run_id"] == os.environ["GITHUB_RUN_ID"]
            and transport["run_attempt"] == os.environ["GITHUB_RUN_ATTEMPT"],
            "Uploaded immutable-object receipt differs from actual bytes")
    receipt = validator.decode(files[PACKET + "render/render-receipt.json"])
    prep = receipt["live_preparation"]
    live = prep["live_main_commit"]
    require(re.fullmatch(r"[a-f0-9]{40}", live), "Invalid qualified main")
    workspace = Path(prep["workspace_path"]).resolve()
    require(workspace.is_dir() and workspace != ROOT and not workspace.is_relative_to(ROOT),
            "Invalid separate prepared workspace")
    require(subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=workspace).decode().strip()
            == prep["workspace_commit"], "Prepared local-only workspace changed")
    for path in validator.PUBLISHED:
        require(read(workspace, path) == files[path], "Workspace and actual packet bytes differ: " + path)
    for path, digest in receipt["input_sha256"].items():
        require(fingerprint(read(workspace, path))["sha256"] == digest,
                "A protected source/publication input changed after the normal builder: " + path)
    inventory = {r["path"]: r for r in prep["owned_overlay_inventory"]}
    require(len(inventory) == len(prep["owned_overlay_inventory"])
            and all(own(path) for path in inventory) and DECISION not in inventory,
            "Unexpected or duplicate owned-overlay inventory")
    payload = {}
    for path, record in inventory.items():
        raw = files[path] if path in files else read(workspace, path)
        require(record["mode"] == "100644" and
                fingerprint(raw) == {k: record[k] for k in ("bytes", "sha256", "git_blob_sha1")},
                "Prepared owned source changed: " + path)
        payload[path] = raw
    payload.update(files)
    payload[TRANSPORT] = transport_raw
    require(len(payload) == len(set(payload)), "Duplicate final path")
    refs_before = check_refs(live)
    # This condition makes the main ancestry gate effective: no later descendant
    # of qualified main can already enter the candidate via its other parent.
    ancestry = subprocess.run(["git", "merge-base", "--is-ancestor", live, EXPECTED_TOPIC_HEAD],
                              cwd=ROOT, stdout=subprocess.PIPE, stderr=subprocess.PIPE)
    require(ancestry.returncode == 1,
            "The other parent already contains qualified main, or its ancestry cannot be verified")
    require(git("cat-file", "-t", EXPECTED_TOPIC_HEAD).strip() == b"commit",
            "Original PR parent is not an available commit")
    decision = {
        "schema": "continuation-homotopy-small-energy-automatic-publication-checks-f15f/v1",
        "status": "automatic-runtime-checks-passed-before-ref-updates",
        "action": "continuation-homotopies--parameter-small-energy",
        "proof_source_commit": PROOF_SOURCE, "provider_source_commit": provider,
        "run_id": int(os.environ["GITHUB_RUN_ID"]), "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
        "qualified_main": live, "expected_original_topic_head": EXPECTED_TOPIC_HEAD,
        "original_pr": PR_NUMBER, "refs_before": refs_before,
        "original_independent_mathematical_and_native_acceptance_preserved": True,
        "original_source_bindings": 31, "accepted_project_import_closure_sources": 1176,
        "actual_output_objects_revalidated": 17,
        "actual_qualified_publication_inputs": len(prep["qualified_publication_input_hashes"]),
        "actual_status_counts": receipt["status_counts"],
        "node_count": receipt["node_count"], "edge_count": receipt["edge_count"],
        "transport_receipt": fingerprint(transport_raw),
        "output_objects": {p: fingerprint(raw) for p, raw in sorted(files.items())},
        "only_fixed_original_topic_and_main_ref_targets": True,
        "force": False, "ordinary_server_protections_preserved": True,
        "other_parent_cannot_contain_a_later_main_descendant": True,
        "scope": "Automatic runtime publication validation using reviewed source and the already independently accepted S2 proof. No new Lean execution, prepublication human download review of this run, or peer proof acceptance is claimed. Independent postpublication review is separate.",
    }
    decision_raw = encode(decision)
    payload[DECISION] = decision_raw
    allowed = set(inventory) | set(files) | {TRANSPORT, DECISION}
    require(set(payload) == allowed and len(files) == 17, "Final path set differs")
    baseline = tree(live)
    expected_tree = dict(baseline)
    entries = []
    with tempfile.TemporaryDirectory(prefix="f15f-publication-index-") as temporary:
        env = {"GIT_INDEX_FILE": str(Path(temporary) / "index")}
        git("read-tree", live, extra_env=env)
        rows = []
        for path, raw in sorted(payload.items()):
            oid = git("hash-object", "-w", "--stdin", data=raw).decode().strip()
            require(oid == fingerprint(raw)["git_blob_sha1"], "Local Git blob identity differs")
            rows.append(("100644 " + oid + "\t" + path + "\0").encode())
            item = {"path": path, "mode": "100644", "type": "blob", "sha": oid}
            entries.append(item)
            expected_tree[path] = {k: item[k] for k in ("mode", "type", "sha")}
        git("update-index", "-z", "--index-info", data=b"".join(rows), extra_env=env)
        local_tree = git("write-tree", extra_env=env).decode().strip()
    require(tree(local_tree) == expected_tree,
            "Local final tree is not exactly current main plus the validated owned/output inventory")
    result = {"schema": "continuation-homotopy-small-energy-ref-publication-result-f15f/v1",
              "status": "validated-before-remote-tree-or-ref-updates", "provider_source_commit": provider,
              "proof_source_commit": PROOF_SOURCE, "qualified_main": live,
              "original_topic_before": EXPECTED_TOPIC_HEAD, "local_tree": local_tree,
              "run_id": int(os.environ["GITHUB_RUN_ID"]), "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
              "automatic_decision": fingerprint(decision_raw), "force": False,
              "scope": "Publication result; automatic checks before publication and independent postpublication review are distinguished."}
    save_result(result)
    try:
        # All actual data objects were already uploaded by the unchanged uploader.
        # Only the small, explicit automatic decision is new here.
        store_blob(decision_raw)
        remote_tree = api("POST", "git/trees", {"base_tree": git("rev-parse", live + "^{tree}").decode().strip(),
                                              "tree": entries})
        require(remote_tree["sha"] == local_tree, "GitHub tree differs from the complete local candidate")
        commit = api("POST", "git/commits", {
            "message": "Formalize uniform continuation homotopy small energy (#232)\n\n"
                       "Publish the independently accepted S2 proof and exact source-closure-preserving "
                       "current-main metadata after reviewed automatic runtime output checks. "
                       "Preserve all peer records and frozen inputs. No new mathematical assumption "
                       "or new Lean execution is claimed.",
            "tree": local_tree, "parents": [live, EXPECTED_TOPIC_HEAD]})
        final = commit["sha"]
        require(re.fullmatch(r"[a-f0-9]{40}", final) and commit["tree"]["sha"] == local_tree
                and [p["sha"] for p in commit["parents"]] == [live, EXPECTED_TOPIC_HEAD],
                "Created merge commit has another tree or parent sequence")
        result["final_commit"] = final
        result["parents"] = [live, EXPECTED_TOPIC_HEAD]
        result["status"] = "reviewed-final-commit-created; no-ref-updated"
        save_result(result)
        check_refs(live)
        topic_result = api("PATCH", "git/refs/heads/" + TOPIC_BRANCH, {"sha": final, "force": False})
        require(topic_result["object"]["sha"] == final, "Original topic update returned another commit")
        result["topic_updated_to"] = final
        result["status"] = "original-topic-updated; main-update-pending"
        save_result(result)
        # Recheck the live main immediately. Even a race after this read is
        # rejected by the server's non-force ancestry check.
        require(ref("main") == live, "A peer won main after the topic update; stop without touching main")
        main_result = api("PATCH", "git/refs/heads/main", {"sha": final, "force": False})
        require(main_result["object"]["sha"] == final, "Main update returned another commit")
        result["main_update_response_sha"] = final
        result["status"] = "main-updated-by-ordinary-non-force-merge"
        result["publication_confirmed_by_update_response"] = True
        save_result(result)
        # The response above proves publication. A later peer may already have
        # advanced main; record that observation without falsely undoing success.
        try:
            result["observed_main_after"] = ref("main")
            result["observed_original_topic_after"] = ref(TOPIC_BRANCH)
            pr = api("GET", "pulls/232")
            result["pr_after"] = {"number": pr["number"], "state": pr["state"],
                                  "draft": pr["draft"], "merged": pr["merged"],
                                  "merge_commit_sha": pr.get("merge_commit_sha")}
        except Exception as observation_error:
            result["postpublication_observation_error"] = str(observation_error)
        result["independent_postpublication_review_pending"] = True
        save_result(result)
        print("HOMOTOPY_F15F_REF_PUBLICATION " + json.dumps(result, sort_keys=True), flush=True)
    except Exception as error:
        # A denied ordinary update is never retried with force, bypass or a
        # different branch. The reviewed topic may have advanced before main
        # loses a race; that exact state is retained for the sole publisher.
        result["error"] = str(error)
        result["failed_without_force_or_protection_bypass"] = True
        save_result(result)
        print("HOMOTOPY_F15F_REF_PUBLICATION " + json.dumps(result, sort_keys=True), flush=True)
        raise


if __name__ == "__main__":
    main()
