#!/usr/bin/env python3
"""Qualify a live main snapshot and prepare a local-only publication checkout.

This is publication compatibility checking, not mathematical proof acceptance.
It never writes a GitHub object or ref. The proof acceptance remains the exact
reviewed S2 acceptance; only its publication base and publication reviews change.
"""
from __future__ import annotations

import argparse
from collections import Counter
import copy
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess

REPOSITORY = "gexahedron/unit-vector-flows-lean"
REMOTE = "https://github.com/" + REPOSITORY + ".git"
BRANCH = "codex/homotopy-small-energy-render-20261210-f15f"
BASELINE = "f2f858fc694796e90d930def19daf7d940044472"
SEED_COMMIT = "5db0aa3612ab46010cf1926a9b5fa2496f384470"
ACTION = "continuation-homotopies--parameter-small-energy"
PREFIX = "docs/validation/continuation-homotopy-small-energy-f15f/"
PACKET = PREFIX + "accepted-s2/"
ACCEPTANCE = PACKET + "acceptance.json"
PREVIOUS = PACKET + "acceptance-before-live-publication.json"
QUALIFICATION = PACKET + "publication-live-main-review.json"
CLOSURE_REVIEW = PACKET + "publication-import-closure-review.json.gz"
CLOSURE_SHA256 = "58038a3e575aba6cd4132b0580f77287debdf204fce0f19e9c16df95dce3ee12"
CLOSURE_PACKED_SHA256 = "1d3e58aa0a404ebc4ee1973cf576cb5a28bac4fa06c83058f485b17704486ae2"
CLOSURE_BLOB = "44bba14390d25049927942877d16ed84a9668f51"
SEED_SHA256 = "bd82a8656e396b16cd61802b2bbb4fe2b1972f737dc0405008f0dc377e200552"
SEED_BLOB = "ea56baca279f9836d510d601cee8d884b6517151"
ORIGINAL_NODE = "3a8ea8802aa4c46d78a832e05e522607f9186e1206b15f7a6b7436d16132a2bc"
METADATA = ("blueprint/milestones.json", "blueprint/atomic/catalogue.json",
            "blueprint/evidence/complete-source-audit.json", "blueprint/math-references.json",
            "blueprint/README.md")
FROZEN = ("blueprint/frozen.json", "blueprint/frozen_layout.json",
          "blueprint/frozen.lock.json", "blueprint/layout_areas.json")
GENERATED = ("blueprint/index.html", "blueprint/dependency_graph.svg",
             "blueprint/archived.html", "blueprint/bundled.html")
BUILDER_INPUTS = ("blueprint/build.py", "blueprint/organized_layout.py",
                  "blueprint/template.html", "blueprint/archive_template.html")
OWN_PREFIXES = ("JainFirst/Unconditional/ContinuationHomotopySmallEnergy/", PREFIX,
                "docs/validation/homotopy-small-energy-20261210-f15f/")
OWN_FILES = {
    ".github/workflows/homotopy-small-energy-blueprint-f15f.yml",
    ".github/workflows/homotopy-small-energy-object-upload-f15f.yml",
    "ci/lean/contributions/continuation-homotopy-small-energy-20261210-f15f.json",
    "tools/lean/continuation_homotopy_small_energy_audit_f15f.py",
}
PEER_METADATA = ("blueprint/atomic/decisions.json", "blueprint/atomic/manifest.json", "leftover_plan.md")
HISTORY_ADDITION = "blueprint/atomic/history/further-proof-reduction-7257-before.json"
ALLOWED_MODIFIED = set(METADATA + FROZEN + GENERATED + PEER_METADATA
                       + ("README.md", "blueprint/coordination.md"))
REVIEWED_DISJOINT_CHANGES = {
    "JainFirst/Pairwise/NativeRelativeContinuationSectionMovingAttachment.lean":
        ("ef80048bcd57012e9fc7eff55fb47b3eced98017", "ae95ac4149ed370a9b7e77589761ff67eb75a1ee"),
    "JainFirst/Pairwise/NativeRelativeContinuationSectionMovingSelectedAttachment.lean":
        ("8cd59791d9e0cbe9bf058570efe23cba828a235b", "8cacd7bfdd2845d6564cc0552735e85ae3fd0f54"),
}
REVIEWED_PAPER_CHANGES = {
    "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex":
        ("989aa144cb30cfc23a40119ad34f10212b403f1c", "e3e8e195aaad7acdf6435d6756e567a9e123a809"),
    "paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf":
        ("3cea0c50a811d01174863239ee5160a4e2487a1d", "87960a2e35a3b7660149ddfca11e357f78f0ee18"),
}
PAPER_REVIEW = PACKET + "publication-paper-628-compatibility.json"
PAPER_REVIEW_BYTES = 9267
PAPER_REVIEW_SHA256 = "b1527dadae100b96ac6bb861976125712350282c6031b21b45aa6d259a5557b8"
PAPER_REVIEW_BLOB = "b3fdfdf153f0dbdd4c862d80d863ab4b2611c860"
PAPER_TEX = "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex"
PAPER_START = "Let $V:L\\leadsto(L_1,L_2)\\subset\\CC\\times M$".encode("ascii")
PAPER_END = "Count these ordinary moving-boundary continuation strips in both".encode("ascii")
PAPER_INPUT_BLOCK_BYTES = 18423
PAPER_INPUT_BLOCK_SHA256 = "39cd8c30a70bc9027a0758824fba57b202a6642026f85efc2c484aae763de390"
PAPER_SIGN_CONVENTION = "formal development uses $\\iota_{X_K}\\omega=dK$ with $K=-H$,\nwhich preserves the vector field and the Floer equation. Its endpoint\nnames \\texttt{input} and \\texttt{output} denote the positive and negative\nends, respectively.\nThe ".encode("ascii")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def blob(raw):
    return hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()


def encode(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()


def record(path, raw):
    return {"path": path, "bytes": len(raw), "sha256": sha(raw), "git_blob_sha1": blob(raw)}


def git(root, *args):
    return subprocess.check_output(["git", *args], cwd=root)


def valid_path(path):
    p = Path(path)
    require(not p.is_absolute() and ".." not in p.parts and p.as_posix() == path
            and "\n" not in path and "\r" not in path and "\t" not in path,
            "Invalid repository path: " + path)
    return path


def tree(root, commit):
    result = {}
    for entry in git(root, "ls-tree", "-r", "-z", commit).split(b"\0"):
        if not entry:
            continue
        info, name = entry.split(b"\t", 1)
        mode, kind, oid = info.decode().split()
        path = valid_path(name.decode())
        result[path] = {"mode": mode, "type": kind, "oid": oid}
    return result


def source(root, commit, path):
    return git(root, "show", commit + ":" + valid_path(path))


def own(path):
    return path in OWN_FILES or path.startswith(OWN_PREFIXES)


def node_digest(node):
    omit = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    return sha(json.dumps({k: v for k, v in node.items() if k not in omit},
                          ensure_ascii=False, sort_keys=True).encode())


def allowed_peer_addition(path):
    if own(path):
        return False
    return (path == HISTORY_ADDITION
            or path.startswith(("docs/validation/", "docs/coordination/", "docs/research/", "blueprint/evidence/"))
            or (path.startswith(("JainFirst/", "UnitVectorFlows/")) and path.endswith(".lean"))
            or (path.startswith("tools/lean/") and path.endswith((".py", ".md", ".json")))
            or (path.startswith("ci/lean/contributions/") and path.endswith(".json"))
            or (path.startswith(".github/workflows/") and path.endswith((".yml", ".yaml"))))


def qualify(root, provider, live):
    require(subprocess.run(["git", "merge-base", "--is-ancestor", BASELINE, live],
                           cwd=root).returncode == 0,
            "Live main is not a descendant of the reviewed compatibility baseline")
    seed_raw = source(root, provider, ACCEPTANCE)
    require(sha(seed_raw) == SEED_SHA256 and blob(seed_raw) == SEED_BLOB,
            "Provider does not contain the exact independently accepted seed")
    seed = json.loads(seed_raw)
    require(len(seed["reviews"]) == 37 and len(seed["source_files"]) == 31,
            "Original review or source scope changed")
    baseline_tree, live_tree, provider_tree = (tree(root, ref) for ref in (BASELINE, live, provider))
    paper_review_raw = source(root, provider, PAPER_REVIEW)
    require(len(paper_review_raw) == PAPER_REVIEW_BYTES
            and sha(paper_review_raw) == PAPER_REVIEW_SHA256
            and blob(paper_review_raw) == PAPER_REVIEW_BLOB,
            "The independently reviewed owned-paper compatibility record changed")
    paper_review = json.loads(paper_review_raw)
    require(paper_review["schema"] == "continuation-homotopy-small-energy-paper-compatibility-f15f/v1"
            and paper_review["paper_original_homotopy_inputs_and_small_energy_contract_preserved"] is True
            and paper_review["whole_paper_content_unchanged"] is False,
            "The paper review has another scope")
    closure_archive = source(root, provider, CLOSURE_REVIEW)
    require(len(closure_archive) == 161299 and sha(closure_archive) == CLOSURE_PACKED_SHA256
            and blob(closure_archive) == CLOSURE_BLOB,
            "Independently reviewed import-closure archive changed")
    closure_raw = gzip.decompress(closure_archive)
    require(len(closure_raw) == 1090346 and sha(closure_raw) == CLOSURE_SHA256,
            "Decoded reviewed tested-source import closure changed")
    closure = json.loads(closure_raw)
    require(closure["schema"] == "continuation-homotopy-small-energy-tested-merge-import-closure-f15f/v1"
            and closure["status"] == "passed"
            and closure["tested_merge_commit"] == seed["tested_merge_commit"]
            and closure["proof_source_commit"] == seed["proof_source_commit"]
            and closure["all22_accepted_root_fingerprints_match"] is True
            and closure["no_unresolved_project_imports"] is True
            and closure["source_bytes_match_exact_git_tree"] is True,
            "Import-closure certificate has another proof or incomplete scope")
    source_files = closure["source_files"]
    closure_paths = {item["path"] for item in source_files}
    require(len(source_files) == len(closure_paths) == closure["project_source_count"] == 1176,
            "Incomplete or duplicate project import closure")
    expected_roots = sorted(item["path"][:-5].replace("/", ".") for item in seed["source_files"]
                            if item["path"].endswith(".lean"))
    require(sorted(closure["roots"]) == expected_roots and len(expected_roots) == 22,
            "Import closure is not rooted at all accepted fresh modules")
    require(set(closure["absent_paths"]) == set(REVIEWED_DISJOINT_CHANGES)
            and not (closure_paths & set(REVIEWED_DISJOINT_CHANGES)),
            "An allowed peer source change reaches the accepted proof import closure")
    owned_closure_count = 0
    for item in source_files:
        path = valid_path(item["path"])
        require(path.startswith("JainFirst/") and path.endswith(".lean"),
                "Unexpected project import namespace")
        is_owned = path.startswith(OWN_PREFIXES[0])
        current_tree = provider_tree if is_owned else live_tree
        require(path in current_tree and current_tree[path]["type"] == "blob"
                and current_tree[path]["mode"] == "100644"
                and current_tree[path]["oid"] == item["git_blob_sha1"],
                "An accepted transitive project source changed: " + path)
        owned_closure_count += int(is_owned)
    require(owned_closure_count == 22, "Wrong owned/inherited import-closure partition")
    changed = []
    disjoint_changes = []
    paper_changes = []
    for path in sorted(set(baseline_tree) | set(live_tree)):
        old, new = baseline_tree.get(path), live_tree.get(path)
        if old == new:
            continue
        require(new is not None, "Live main deletes a baseline path: " + path)
        require(new["type"] == "blob" and new["mode"] in {"100644", "100755"},
                "Nonregular live-main change: " + path)
        require(not own(path), "Live main changed an owned overlay path: " + path)
        if old is None:
            require(allowed_peer_addition(path), "Unqualified live-main addition: " + path)
        else:
            require(old["mode"] == new["mode"], "Live-main mode change: " + path)
            if path in REVIEWED_DISJOINT_CHANGES:
                require((old["oid"], new["oid"]) == REVIEWED_DISJOINT_CHANGES[path]
                        and old["mode"] == new["mode"] == "100644",
                        "Reviewed disjoint peer change has different source bytes: " + path)
                disjoint_changes.append({"path": path, "before_git_blob_sha1": old["oid"],
                    "after_git_blob_sha1": new["oid"], "outside_accepted_project_import_closure": True})
            elif path in REVIEWED_PAPER_CHANGES:
                require((old["oid"], new["oid"]) == REVIEWED_PAPER_CHANGES[path]
                        and old["mode"] == new["mode"] == "100644",
                        "Reviewed paper change has different bytes: " + path)
                if path == PAPER_TEX:
                    old_tex, new_tex = source(root, BASELINE, path), source(root, live, path)
                    regions = []
                    for text in (old_tex, new_tex):
                        require(text.count(PAPER_START) == text.count(PAPER_END) == 1,
                                "Original paper-input region anchors are ambiguous")
                        start = text.index(PAPER_START)
                        end = text.index(PAPER_END, start)
                        regions.append(text[start:end])
                    require(regions[0] == regions[1] and len(regions[0]) == PAPER_INPUT_BLOCK_BYTES
                            and sha(regions[0]) == PAPER_INPUT_BLOCK_SHA256
                            and new_tex.count(PAPER_SIGN_CONVENTION) == 1,
                            "The original homotopy/comparison inputs or sign dictionary changed")
                paper_changes.append({"path": path, "before_git_blob_sha1": old["oid"],
                    "after_git_blob_sha1": new["oid"],
                    "preserves_original_homotopy_inputs_and_small_energy_contract": True})
            else:
                require(path in ALLOWED_MODIFIED or path.startswith(("docs/validation/", "docs/coordination/")),
                        "Existing proof/compiler/paper/builder/control input changed: " + path)
        changed.append({"path": path, "status": "added" if old is None else "modified",
                        "before": old, "after": new})
    require({item["path"] for item in disjoint_changes} == set(REVIEWED_DISJOINT_CHANGES),
            "Current main does not contain exactly the separately reviewed disjoint source changes")
    require({item["path"] for item in paper_changes} == set(REVIEWED_PAPER_CHANGES),
            "Current main does not contain exactly the separately reviewed paper changes")
    for path in BUILDER_INPUTS + (".github/workflows/lean-ci.yml",):
        require(live_tree[path] == baseline_tree[path], "Pinned publication code changed: " + path)
    require(live_tree["blueprint/build.py"]["oid"] == "ab5c36853cf263b5d3e3b8d00fbec0909bb3b6f7",
            "Normal builder source is not the reviewed builder")
    before_doc = json.loads(source(root, BASELINE, METADATA[0]))
    live_doc = json.loads(source(root, live, METADATA[0]))
    before = {n["id"]: n for n in before_doc["nodes"]}
    current = {n["id"]: n for n in live_doc["nodes"]}
    require(len(current) == len(live_doc["nodes"]), "Duplicate active action")
    original = before[ACTION]
    require(original["status"] == "open" and node_digest(original) == ORIGINAL_NODE,
            "Reviewed baseline original action differs")
    require(len(original["needs"]) == 3, "Original prerequisite inventory differs")
    for action in (ACTION, *original["needs"]):
        require(current.get(action) == before[action], "Original action/prerequisite changed: " + action)
        if action != ACTION:
            require(current[action]["status"] == "proved", "Original prerequisite is unfinished")
    for path in (METADATA[1],):
        nodes = json.loads(source(root, live, path))["nodes"]
        matches = [n for n in nodes if n["id"] == ACTION]
        require(matches == [original], "Live catalogue action differs")
    for path, group in ((METADATA[2], "activeContracts"), (METADATA[3], "nodes")):
        old = json.loads(source(root, BASELINE, path))[group][ACTION]
        new = json.loads(source(root, live, path))[group][ACTION]
        require(new == old, "Original contract/reference binding changed: " + path)
    overlay = []
    for path, item in sorted(provider_tree.items()):
        if not own(path):
            continue
        require(item["type"] == "blob" and item["mode"] in {"100644", "100755"},
                "Nonregular owned overlay: " + path)
        require(path not in {PREVIOUS, QUALIFICATION, PACKET + "metadata-review.json"},
                "Generated live-publication input is already tracked")
        require(path not in live_tree or live_tree[path] == item,
                "Owned overlay would overwrite a different main file: " + path)
        raw = source(root, provider, path)
        overlay.append({**record(path, raw), "mode": item["mode"]})
    require(len(overlay) >= 85, "Incomplete owned proof/evidence overlay")
    require(sha(source(root, provider, PREFIX + "integrate_metadata.py")) ==
            "33ee3624c9cecd667fc14c854c8486ffad1d267aff579c3abb3fb1300886685b",
            "Reviewed one-action metadata helper changed")
    qualified_paths = set(METADATA + FROZEN + GENERATED + BUILDER_INPUTS +
                          ("README.md", "blueprint/coordination.md", ".github/workflows/lean-ci.yml",
                           "blueprint/atomic/manifest.json", HISTORY_ADDITION)) | set(REVIEWED_PAPER_CHANGES) | set(PEER_METADATA)
    qualified_hashes = {path: sha(source(root, live, path)) for path in sorted(qualified_paths)}
    qualification = {
        "schema": "continuation-homotopy-small-energy-live-main-qualification-f15f/v1",
        "status": "automated-publication-compatibility-passed; independent-final-output-review-pending",
        "action": ACTION, "qualification_baseline_commit": BASELINE,
        "provider_source_commit": provider, "live_main_commit": live,
        "original_seed_acceptance_sha256": SEED_SHA256,
        "complete_git_tree_diff": changed, "owned_overlay_inventory": overlay,
        "qualified_publication_input_hashes": qualified_hashes,
        "original_node_sha256": ORIGINAL_NODE,
        "original_action_and_three_proved_prerequisites_unchanged": True,
        "accepted_project_import_closure_compiler_config_and_builder_inputs_unchanged": True,
        "paper_original_homotopy_inputs_and_small_energy_contract_preserved": True,
        "whole_paper_content_unchanged": False,
        "reviewed_paper_changes": paper_changes,
        "reviewed_paper_compatibility": record(PAPER_REVIEW, paper_review_raw),
        "accepted_project_import_closure_review": record(CLOSURE_REVIEW, closure_archive),
        "accepted_project_import_closure_json_sha256": sha(closure_raw),
        "accepted_project_import_closure_files_verified": len(source_files),
        "reviewed_disjoint_existing_lean_changes": disjoint_changes,
        "peer_metadata_and_frozen_data_preserved_as_current_main_authority": True,
        "status_counts_before": dict(Counter(n["status"] for n in live_doc["nodes"])),
        "node_count": len(live_doc["nodes"]),
        "edge_count": sum(len(n["needs"]) for n in live_doc["nodes"]),
        "mathematical_acceptance_changed": False,
        "independent_final_publication_review_required": True,
        "scope": "Compatibility of a current publication base only. No new Lean execution, peer proof acceptance, GitHub object/ref mutation, or final publication approval is claimed.",
    }
    return seed_raw, seed, overlay, qualified_hashes, qualification


def prepare(root, provider, live, destination):
    seed_raw, seed, overlay, hashes, qualification = qualify(root, provider, live)
    require(not destination.exists(), "Publication worktree path already exists")
    subprocess.run(["git", "worktree", "add", "--detach", "--no-checkout", str(destination), live],
                   cwd=root, check=True)
    subprocess.run(["git", "-c", "core.sparseCheckout=false", "-c", "core.sparseCheckoutCone=false",
                    "read-tree", "--reset", "-u", "HEAD"], cwd=destination, check=True)
    for item in overlay:
        path = destination / item["path"]
        path.parent.mkdir(parents=True, exist_ok=True)
        require(not path.is_symlink() and path.resolve().is_relative_to(destination),
                "Owned overlay path redirected")
        path.write_bytes(source(root, provider, item["path"]))
        path.chmod(0o755 if item["mode"] == "100755" else 0o644)
    for item in seed["source_files"]:
        path = item.get("verification_path", item["path"])
        if "verification_path" in item:
            require(item["path"] == ".github/workflows/lean-ci.yml" and
                    path == PACKET + "producer/lean-ci.yml", "Unexpected historical source relocation")
        raw = (destination / path).read_bytes()
        require(record(item["path"], raw) == {k: item[k] for k in ("path", "bytes", "sha256", "git_blob_sha1")},
                "An accepted proof/compiler source changed: " + path)
    for item in seed["reviews"]:
        actual = record(item["path"], (destination / item["path"]).read_bytes())
        require("sha256" in item and all(actual[k] == item[k] for k in actual if k in item),
                "Original independently reviewed record changed: " + item["path"])
    for path, digest in hashes.items():
        require(sha((destination / path).read_bytes()) == digest,
                "Overlay changed a main publication input: " + path)
    qualification_raw = encode(qualification)
    (destination / PREVIOUS).write_bytes(seed_raw)
    (destination / QUALIFICATION).write_bytes(qualification_raw)
    accepted = copy.deepcopy(seed)
    accepted["metadata_base_commit"] = live
    accepted["metadata_base_files"] = [record(path, (destination / path).read_bytes()) for path in METADATA]
    accepted["publication_control_files"] = [
        {**record(".github/workflows/lean-ci.yml", (destination / ".github/workflows/lean-ci.yml").read_bytes()),
         "source_commit": live}]
    accepted["reviews"] += [record(PREVIOUS, seed_raw), record(QUALIFICATION, qualification_raw)]
    accepted["publication_update"] = {
        "original_proof_acceptance": seed["publication_update"]["original_proof_acceptance"],
        "previous_publication_acceptance": record(PREVIOUS, seed_raw),
        "base_review": record(QUALIFICATION, qualification_raw),
        "previous_metadata_base_commit": seed["metadata_base_commit"], "metadata_base_commit": live,
        "proof_source_provider_validation_scope_and_evidence_boundary_unchanged": True,
        "previous_thirty_seven_review_records_preserved": True,
        "current_peer_blueprint_layout_and_workflow_preserved": True,
        "independent_final_publication_review_required": True,
        "decision": "Existing independent mathematical/native acceptance is unchanged. Current-main publication compatibility was checked automatically against the reviewed baseline; final actual output and provider review is still required. No new proof execution or peer proof acceptance is claimed.",
    }
    mutable = {"metadata_base_commit", "metadata_base_files", "publication_control_files", "reviews", "publication_update"}
    require({k: v for k, v in accepted.items() if k not in mutable} ==
            {k: v for k, v in seed.items() if k not in mutable}, "Original mathematical acceptance changed")
    require(accepted["reviews"][:37] == seed["reviews"], "Original reviews not preserved exactly")
    accepted_raw = encode(accepted)
    (destination / ACCEPTANCE).write_bytes(accepted_raw)
    staged = sorted({item["path"] for item in overlay} | {PREVIOUS, QUALIFICATION})
    # Main ignores generated evidence by default; stage only the already verified
    # explicit owned inventory authorized for this publication.
    subprocess.run(["git", "add", "-f", "--", *staged], cwd=destination, check=True)
    require(set(git(destination, "diff", "--cached", "--name-only").decode().splitlines()) <= set(staged),
            "Unexpected local candidate index change")
    local_tree = git(destination, "write-tree").decode().strip()
    # commit-tree only records an isolated local object. It invokes no worktree hooks
    # and does not create or update any remote or local branch ref.
    local_commit = git(destination, "-c", "user.name=Jain publication preparer",
                       "-c", "user.email=publication@localhost", "commit-tree", local_tree,
                       "-p", live, "-m", "Local-only qualified homotopy publication workspace").decode().strip()
    subprocess.run(["git", "update-ref", "--no-deref", "HEAD", local_commit, live],
                   cwd=destination, check=True)
    require(not git(destination, "status", "--porcelain", "--untracked-files=no").strip(),
            "Local prepared publication checkout is not clean")
    final_inventory = []
    for path in staged:
        raw = (destination / path).read_bytes()
        mode = "100755" if os.access(destination / path, os.X_OK) else "100644"
        final_inventory.append({**record(path, raw), "mode": mode})
    report = {
        "schema": "continuation-homotopy-small-energy-live-preparation-f15f/v1",
        "provider_source_commit": provider, "workspace_commit": local_commit,
        "workspace_tree": local_tree, "workspace_path": str(destination),
        "workspace_parents": [live],
        "workspace_commit_is_local_only": True, "live_main_commit": live,
        "qualification_baseline_commit": BASELINE,
        "original_seed_acceptance_sha256": SEED_SHA256,
        "new_acceptance_sha256": sha(accepted_raw),
        "acceptance_before_live_path": PREVIOUS, "qualification_path": QUALIFICATION,
        "new_acceptance_path": ACCEPTANCE,
        "qualification_sha256": sha(qualification_raw),
        "owned_overlay_inventory": final_inventory,
        "qualified_publication_input_hashes": hashes,
        "original_thirty_seven_reviews_preserved": True,
        "all_thirty_one_original_source_bindings_verified": True,
        "independent_final_publication_review_required": True,
    }
    return report


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--output-worktree", required=True)
    args = parser.parse_args()
    require(__debug__, "Run without Python optimization")
    root = Path(git(Path.cwd(), "rev-parse", "--show-toplevel").decode().strip()).resolve()
    provider = git(root, "rev-parse", "HEAD").decode().strip()
    require(os.environ.get("GITHUB_REPOSITORY") == REPOSITORY and
            os.environ.get("GITHUB_EVENT_NAME") == "push" and
            os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH,
            "Preparer is scoped to the owned repository branch push")
    require(provider == os.environ.get("GITHUB_SHA") == os.environ.get("GITHUB_WORKFLOW_SHA"),
            "Provider source, workflow and initial checkout identities differ")
    require(not git(root, "status", "--porcelain", "--untracked-files=no").strip(),
            "Initial workflow source checkout is not clean")
    subprocess.run(["git", "fetch", "--no-tags", "--filter=blob:none", REMOTE, "refs/heads/main"],
                   cwd=root, check=True)
    live = git(root, "rev-parse", "FETCH_HEAD").decode().strip()
    require(re.fullmatch(r"[a-f0-9]{40}", live), "Invalid fetched main commit")
    destination = Path(args.output_worktree).resolve()
    require(not destination.is_relative_to(root), "Local publication worktree must be separate")
    report = prepare(root, provider, live, destination)
    report_path = Path(git(root, "rev-parse", "--path-format=absolute", "--git-path",
                           "f15f-live-preparation.json").decode().strip())
    require(not report_path.exists(), "Live preparation report already exists")
    report_path.write_bytes((json.dumps(report, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode())
    print("HOMOTOPY_LIVE_PREPARATION_F15F " + json.dumps(report, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()
