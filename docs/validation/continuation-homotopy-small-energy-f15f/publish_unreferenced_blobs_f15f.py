#!/usr/bin/env python3
"""Transfer reviewed evidence bytes to unreferenced Git blobs only.

This program does not accept proofs or alter refs, trees, commits, PRs, or
repository files. Its only network operation is POST to the fixed repository's
git/blobs endpoint. The sole publisher reviews the returned byte-bound map
before deciding whether to include any blob in a later leased commit.
"""
from __future__ import annotations

import argparse
import base64
import gzip
import hashlib
import io
import json
import os
from pathlib import Path
import re
import subprocess
import sys

REPOSITORY = "gexahedron/unit-vector-flows-lean"
SOURCE = "0993efcbd2c0ee1918477c676b6c6db4fd7bb5b6"
PREFIX = "docs/validation/continuation-homotopy-small-energy-f15f/accepted-s2/"
GENERATED = ("blueprint/index.html", "blueprint/dependency_graph.svg",
             "blueprint/archived.html", "blueprint/bundled.html")
METADATA = ("blueprint/milestones.json", "blueprint/atomic/catalogue.json",
            "blueprint/evidence/complete-source-audit.json", "blueprint/math-references.json",
            "blueprint/README.md")
APPLICATION_REVIEW = PREFIX + "metadata-review.json"
ACCEPTANCE = PREFIX + "acceptance.json"
PREVIOUS_ACCEPTANCE = PREFIX + "acceptance-before-live-publication.json"
QUALIFICATION = PREFIX + "publication-live-main-review.json"
PUBLICATION_INPUTS = (ACCEPTANCE, PREVIOUS_ACCEPTANCE, QUALIFICATION)
PUBLISHED = METADATA + GENERATED + (APPLICATION_REVIEW, "README.md") + PUBLICATION_INPUTS
SEED_ACCEPTANCE_SHA256 = "bd82a8656e396b16cd61802b2bbb4fe2b1972f737dc0405008f0dc377e200552"
QUALIFICATION_BASELINE = "f2f858fc694796e90d930def19daf7d940044472"
ORIGINAL_NODE_SHA256 = "3a8ea8802aa4c46d78a832e05e522607f9186e1206b15f7a6b7436d16132a2bc"
FROZEN = ("blueprint/frozen.json", "blueprint/frozen_layout.json",
          "blueprint/frozen.lock.json", "blueprint/layout_areas.json")
BUILDER_INPUTS = ("blueprint/build.py", "blueprint/organized_layout.py",
                  "blueprint/template.html", "blueprint/archive_template.html")
PAPER_INPUTS = (
    "paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf",
    "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex")
QUALIFIED_INPUTS = METADATA + GENERATED + FROZEN + BUILDER_INPUTS + (
    "README.md", "blueprint/coordination.md", ".github/workflows/lean-ci.yml", "blueprint/atomic/manifest.json",
    "blueprint/atomic/decisions.json", "leftover_plan.md",
    "blueprint/atomic/history/further-proof-reduction-7257-before.json") + PAPER_INPUTS
REVIEWED_PAPER_CHANGES = {
    PAPER_INPUTS[0]: ("3cea0c50a811d01174863239ee5160a4e2487a1d",
                      "87960a2e35a3b7660149ddfca11e357f78f0ee18"),
    PAPER_INPUTS[1]: ("989aa144cb30cfc23a40119ad34f10212b403f1c",
                      "e3e8e195aaad7acdf6435d6756e567a9e123a809"),
}

METADATA_HELPER_SHA256 = "33ee3624c9cecd667fc14c854c8486ffad1d267aff579c3abb3fb1300886685b"
CLOSURE_REVIEW = PREFIX + "publication-import-closure-review.json.gz"
PAPER_REVIEW = PREFIX + "publication-paper-628-compatibility.json"
DISJOINT_LEAN_CHANGES = {
    "JainFirst/Pairwise/NativeRelativeContinuationSectionMovingAttachment.lean": (
        "ef80048bcd57012e9fc7eff55fb47b3eced98017", "ae95ac4149ed370a9b7e77589761ff67eb75a1ee"),
    "JainFirst/Pairwise/NativeRelativeContinuationSectionMovingSelectedAttachment.lean": (
        "8cd59791d9e0cbe9bf058570efe23cba828a235b", "8cacd7bfdd2845d6564cc0552735e85ae3fd0f54"),
}

EVIDENCE = {
    "blueprint/milestones.json": [
        1916799,
        "8c3f7744bc81bfda3f0116bc5e7eb37d968da3f3ab7d20145862e11a51f5496e",
        "4741c43c1de24a2937b63425fa26155da4ceea24"
    ],
    "blueprint/atomic/catalogue.json": [
        3214484,
        "8382d7d5227cb96a4011a67d2a754503e30006cc8ed9d7265142682309332793",
        "5da974b7ef93c279683a926b706a76441b6ffbc9"
    ],
    "blueprint/evidence/complete-source-audit.json": [
        4373469,
        "6ed4c7608a710d6e493fc99d26188f82568c0db27d924c688f769ca0ba9cbef6",
        "647bef29a25cec3b3750b1a7a8ab2d0d5cf496f0"
    ],
    "blueprint/math-references.json": [
        302948,
        "831d70e0209777819c80b978cd293c67a88e737854427311599579489fdb16b8",
        "0d4030ef5e6aa4680097211776c87bfb5b427b4e"
    ],
    "blueprint/README.md": [
        73213,
        "9f513e9d0f5599ef179ae7f297873775d55ec5550e8e10b90def1982c2bb536b",
        "a9af787e2a1726d4e3492afedc06630518f40b04"
    ],
    "docs/validation/continuation-homotopy-small-energy-f15f/accepted-s2/packet.json.gz": [
        3082160,
        "10cc6f27c4f6c7c963454f334c7e6b20003dcedbc5e70b370ca4d6ce18c455a8",
        "8e6f8009cda6b6447929f496a4620aedfbf29121"
    ],
    "docs/validation/continuation-homotopy-small-energy-f15f/accepted-s2/relay/relay.zip": [
        3947584,
        "0afdff934f1a320565acfa80560b4874d37f77238045722592c7fe30f5eab1cf",
        "cd737bd3178ab7da6f785474874c35b56d2fdc75"
    ]
}
BRANCHES = {
    "evidence": "codex/homotopy-small-energy-evidence-upload-20261210-f15f",
    "render": "codex/homotopy-small-energy-render-20261210-f15f",
}
MAX_FILE = 32 * 1024 * 1024
MAX_JSON = 128 * 1024 * 1024


def require(condition, message):
    if not condition:
        raise ValueError(message)


def fingerprint(raw):
    return {"bytes": len(raw), "sha256": hashlib.sha256(raw).hexdigest(),
            "git_blob_sha1": hashlib.sha1(b"blob " + str(len(raw)).encode() + b"\0" + raw).hexdigest()}


def no_duplicates(pairs):
    result = {}
    for key, value in pairs:
        require(key not in result, "Duplicate JSON object key")
        result[key] = value
    return result


def decode(raw):
    return json.loads(raw.decode("utf-8"), object_pairs_hook=no_duplicates)


def read_inventory(directory, names):
    require(directory.is_dir() and not directory.is_symlink(), "Missing or linked artifact directory")
    entries = list(directory.rglob("*"))
    require(not any(p.is_symlink() for p in entries), "Linked artifact entry")
    require({p.relative_to(directory).as_posix() for p in entries if p.is_file()} == set(names),
            "Artifact inventory differs from the literal whitelist")
    result = {}
    for name in names:
        p = directory / name
        require(p.is_file() and p.stat().st_size <= MAX_FILE, "Missing or oversized artifact entry")
        result[name] = p.read_bytes()
    return result


def prepare_evidence(directory):
    files = read_inventory(directory, EVIDENCE)
    for name, (size, digest, git_sha) in EVIDENCE.items():
        require(fingerprint(files[name]) == {"bytes": size, "sha256": digest, "git_blob_sha1": git_sha},
                "Exact independently reviewed evidence bytes differ: " + name)
    return files



def record(path, raw):
    return {"path": path, **fingerprint(raw)}


def overlay_inventory(rows):
    require(isinstance(rows, list) and rows, "Missing owned overlay inventory")
    result = {}
    for item in rows:
        require(set(item) == {"path", "bytes", "sha256", "git_blob_sha1", "mode"},
                "Unexpected overlay record shape")
        path = item["path"]
        p = Path(path)
        require(not p.is_absolute() and ".." not in p.parts and p.as_posix() == path
                and not any(c in path for c in "\n\r\t") and path not in result,
                "Invalid or duplicate overlay path")
        require(type(item["bytes"]) is int and item["bytes"] >= 0
                and re.fullmatch(r"[a-f0-9]{64}", item["sha256"])
                and re.fullmatch(r"[a-f0-9]{40}", item["git_blob_sha1"])
                and item["mode"] in ("100644", "100755"), "Invalid overlay fingerprint")
        result[path] = item
    return result


def validate_closure_review(qualification, provider_overlay, final_overlay):
    review = qualification["accepted_project_import_closure_review"]
    require(set(review) == {"path", "bytes", "sha256", "git_blob_sha1"}
            and review["path"] == CLOSURE_REVIEW
            and type(review["bytes"]) is int and review["bytes"] > 0
            and re.fullmatch(r"[a-f0-9]{64}", review["sha256"])
            and re.fullmatch(r"[a-f0-9]{40}", review["git_blob_sha1"]),
            "Accepted project import-closure review has another identity")
    count = qualification["accepted_project_import_closure_files_verified"]
    require(type(count) is int and count > 0,
            "Accepted project import closure has no positively verified file inventory")
    changes = qualification["reviewed_disjoint_existing_lean_changes"]
    require(isinstance(changes, list) and len(changes) == len(DISJOINT_LEAN_CHANGES),
            "Existing Lean change exception inventory differs")
    seen = set()
    for change in changes:
        require(set(change) == {"path", "before_git_blob_sha1", "after_git_blob_sha1",
                                "outside_accepted_project_import_closure"}
                and change["path"] in DISJOINT_LEAN_CHANGES
                and change["path"] not in seen
                and change["outside_accepted_project_import_closure"] is True,
                "Unreviewed or in-closure existing Lean change")
        seen.add(change["path"])
        require((change["before_git_blob_sha1"], change["after_git_blob_sha1"]) ==
                    DISJOINT_LEAN_CHANGES[change["path"]],
                "Disjoint existing Lean change is outside the exact reviewed before/after pins")
    require(seen == set(DISJOINT_LEAN_CHANGES)
            and provider_overlay.get(CLOSURE_REVIEW) == {**review, "mode": "100644"}
            and final_overlay.get(CLOSURE_REVIEW) == provider_overlay[CLOSURE_REVIEW],
            "Closure-review fingerprint differs from the preserved provider/workspace source")

def validate_live_publication(result, receipt, producer_head):
    prep = receipt["live_preparation"]
    prep_raw = (json.dumps(prep, ensure_ascii=False, sort_keys=True, indent=2) + "\n").encode()
    require(fingerprint(prep_raw)["sha256"] == receipt["live_preparation_sha256"]
            and prep["schema"] == "continuation-homotopy-small-energy-live-preparation-f15f/v1",
            "Canonical live-preparation binding differs")
    live = prep["live_main_commit"]
    require(all(re.fullmatch(r"[a-f0-9]{40}", prep[k]) for k in
                ("live_main_commit", "workspace_commit", "workspace_tree"))
            and prep["provider_source_commit"] == producer_head
            and receipt["workspace_commit"] == prep["workspace_commit"]
            and receipt["workspace_tree"] == prep["workspace_tree"]
            and receipt["metadata_base_commit"] == live
            and prep["workspace_parents"] == [live]
            and prep["workspace_commit_is_local_only"] is True
            and prep["qualification_baseline_commit"] == QUALIFICATION_BASELINE
            and prep["original_seed_acceptance_sha256"] == SEED_ACCEPTANCE_SHA256
            and prep["original_thirty_seven_reviews_preserved"] is True
            and prep["all_thirty_one_original_source_bindings_verified"] is True
            and prep["independent_final_publication_review_required"] is True,
            "Live/provider/local-workspace identities or preservation gates differ")
    require(prep["acceptance_before_live_path"] == PREVIOUS_ACCEPTANCE
            and prep["qualification_path"] == QUALIFICATION
            and prep["new_acceptance_path"] == ACCEPTANCE,
            "Live preparation names an unexpected publication path")
    hashes = {name: fingerprint(result[name])["sha256"] for name in PUBLICATION_INPUTS}
    require(receipt["publication_input_sha256"] == hashes
            and hashes[PREVIOUS_ACCEPTANCE] == receipt["seed_acceptance_sha256"] == SEED_ACCEPTANCE_SHA256
            and hashes[ACCEPTANCE] == prep["new_acceptance_sha256"] == receipt["acceptance_sha256"]
            and hashes[QUALIFICATION] == prep["qualification_sha256"],
            "Actual publication input bytes differ from preparation/renderer")
    seed = decode(result[PREVIOUS_ACCEPTANCE])
    accepted = decode(result[ACCEPTANCE])
    qualification = decode(result[QUALIFICATION])
    mutable = {"metadata_base_commit", "metadata_base_files", "publication_control_files",
               "reviews", "publication_update"}
    require(set(seed) == set(accepted)
            and {k: v for k, v in seed.items() if k not in mutable} ==
                {k: v for k, v in accepted.items() if k not in mutable}
            and seed["status"] == "accepted" and seed["proof_source_commit"] == SOURCE
            and len(seed["source_files"]) == 31 and len(seed["reviews"]) == 37
            and accepted["metadata_base_commit"] == live,
            "Original accepted mathematics/source/provider/validation scope changed")
    new_reviews = [record(PREVIOUS_ACCEPTANCE, result[PREVIOUS_ACCEPTANCE]),
                   record(QUALIFICATION, result[QUALIFICATION])]
    require(accepted["reviews"] == seed["reviews"] + new_reviews,
            "Original 37 reviews or the exact two live-publication additions changed")
    update = accepted["publication_update"]
    require(update["original_proof_acceptance"] == seed["publication_update"]["original_proof_acceptance"]
            and update["previous_publication_acceptance"] == new_reviews[0]
            and update["base_review"] == new_reviews[1]
            and update["previous_metadata_base_commit"] == seed["metadata_base_commit"]
            and update["metadata_base_commit"] == live
            and all(update[k] is True for k in (
                "proof_source_provider_validation_scope_and_evidence_boundary_unchanged",
                "previous_thirty_seven_review_records_preserved",
                "current_peer_blueprint_layout_and_workflow_preserved",
                "independent_final_publication_review_required")),
            "Successor acceptance has another publication-only scope")
    require(qualification["schema"] == "continuation-homotopy-small-energy-live-main-qualification-f15f/v1"
            and qualification["action"] == "continuation-homotopies--parameter-small-energy"
            and qualification["provider_source_commit"] == producer_head
            and qualification["live_main_commit"] == live
            and qualification["qualification_baseline_commit"] == QUALIFICATION_BASELINE
            and qualification["original_seed_acceptance_sha256"] == SEED_ACCEPTANCE_SHA256
            and qualification["original_node_sha256"] == ORIGINAL_NODE_SHA256
            and qualification["mathematical_acceptance_changed"] is False
            and all(qualification[k] is True for k in (
                "original_action_and_three_proved_prerequisites_unchanged",
                "accepted_project_import_closure_compiler_config_and_builder_inputs_unchanged",
                "paper_original_homotopy_inputs_and_small_energy_contract_preserved",
                "peer_metadata_and_frozen_data_preserved_as_current_main_authority",
                "independent_final_publication_review_required")),
            "Included live qualification differs from the accepted compatibility scope")
    expected_paper_changes = [
        {"path": path, "before_git_blob_sha1": pins[0], "after_git_blob_sha1": pins[1],
         "preserves_original_homotopy_inputs_and_small_energy_contract": True}
        for path, pins in sorted(REVIEWED_PAPER_CHANGES.items())]
    require(qualification["reviewed_paper_changes"] == expected_paper_changes
            and qualification["whole_paper_content_unchanged"] is False,
            "Paper changes exceed the exact scoped review or claim whole-paper identity")
    paper_review = qualification["reviewed_paper_compatibility"]
    require(set(paper_review) == {"path", "bytes", "sha256", "git_blob_sha1"}
            and paper_review["path"] == PAPER_REVIEW
            and type(paper_review["bytes"]) is int and paper_review["bytes"] > 0
            and re.fullmatch(r"[a-f0-9]{64}", paper_review["sha256"])
            and re.fullmatch(r"[a-f0-9]{40}", paper_review["git_blob_sha1"]),
            "Scoped paper-compatibility review has another identity")
    qualified = prep["qualified_publication_input_hashes"]
    require(qualified == qualification["qualified_publication_input_hashes"]
            and set(qualified) == set(QUALIFIED_INPUTS)
            and all(re.fullmatch(r"[a-f0-9]{64}", h) for h in qualified.values()),
            "Qualified current-main input hash inventory differs")
    require(len(accepted["metadata_base_files"]) == len(METADATA)
            and {r["path"] for r in accepted["metadata_base_files"]} == set(METADATA)
            and all(r["sha256"] == qualified[r["path"]] for r in accepted["metadata_base_files"]),
            "Successor acceptance has another metadata base")
    controls = accepted["publication_control_files"]
    require(len(controls) == 1 and controls[0]["path"] == ".github/workflows/lean-ci.yml"
            and controls[0]["source_commit"] == live
            and controls[0]["sha256"] == qualified[".github/workflows/lean-ci.yml"],
            "Current main workflow binding differs")
    provider_overlay = overlay_inventory(qualification["owned_overlay_inventory"])
    final_overlay = overlay_inventory(prep["owned_overlay_inventory"])
    validate_closure_review(qualification, provider_overlay, final_overlay)
    require(provider_overlay.get(PAPER_REVIEW) == {**paper_review, "mode": "100644"}
            and final_overlay.get(PAPER_REVIEW) == provider_overlay[PAPER_REVIEW],
            "Scoped paper review differs from the preserved provider/workspace source")
    require(set(final_overlay) == set(provider_overlay) | {PREVIOUS_ACCEPTANCE, QUALIFICATION}
            and APPLICATION_REVIEW not in final_overlay,
            "Prepared workspace overlay has an unexpected path")
    for path, item in provider_overlay.items():
        if path != ACCEPTANCE:
            require(final_overlay[path] == item, "Provider overlay bytes changed: " + path)
    for path in PUBLICATION_INPUTS:
        require(final_overlay[path] == {**record(path, result[path]), "mode": "100644"},
                "Prepared publication input differs from actual packet: " + path)
    application = receipt["metadata_application"]
    require(qualification["status_counts_before"] == application["status_counts_before"]
            and qualification["node_count"] == receipt["node_count"]
            and qualification["edge_count"] == receipt["edge_count"]
            and application["original_node_sha256"] == ORIGINAL_NODE_SHA256
            and receipt["peer_actions_unchanged"] == receipt["node_count"] - 1,
            "Qualified graph and actual single-action application differ")
    for name in METADATA:
        require(qualified[name] == receipt["metadata_before_sha256"][name],
                "Applied metadata started from another live base: " + name)
    require(set(receipt["before_generated_sha256"]) == set(GENERATED)
            and all(qualified[name] == receipt["before_generated_sha256"][name] for name in GENERATED),
            "Generated outputs started from another live base")
    for name in set(QUALIFIED_INPUTS) - set(METADATA + GENERATED + ("README.md",)):
        require(receipt["input_sha256"][name] == qualified[name],
                "Protected live-main input changed: " + name)
    for name in PUBLICATION_INPUTS:
        require(receipt["input_sha256"][name] == hashes[name],
                "Publication input changed during rendering: " + name)
    readme = receipt["root_readme_count_update"]
    before = application["status_counts_before"]
    after = application["status_counts_after"]
    displayed = readme["displayed_before_counts"]
    labels = ("proved", "open", "conditional")
    require(set(displayed) == set(labels)
            and all(type(displayed[k]) is int and displayed[k] >= 0 for k in labels)
            and sum(displayed.values()) == receipt["node_count"]
            and readme["actual_before_counts"] == before
            and readme["displayed_counts_were_current"] is
                all(displayed[k] == before.get(k, 0) for k in labels),
            "Displayed and actual root README counts are not precisely distinguished")
    def headline(counts):
        return (f"The active blueprint has **{receipt['node_count']} actions and {receipt['edge_count']} arrows: "
                f"{counts.get('proved', 0)} Formalized, {counts.get('open', 0)} Open and "
                f"{counts.get('conditional', 0)} Conditional**.")
    require(readme["path"] == "README.md" and readme["metadata_base_commit"] == live
            and readme["all_other_bytes_unchanged"] is True
            and readme["historical_peer_prose_untouched"] is True
            and readme["before_headline"] == headline(displayed)
            and readme["after_headline"] == headline(after),
            "Root README update has another scope or count sentence")
    old, new = readme["before_headline"].encode(), readme["after_headline"].encode()
    actual = result["README.md"]
    require(actual.count(new) == 1, "Missing or ambiguous updated root headline")
    reconstructed = actual.replace(new, old, 1)
    require(reconstructed.count(old) == 1 and reconstructed.replace(old, new, 1) == actual
            and readme["changed"] is (actual != reconstructed)
            and fingerprint(actual) == readme["after"]
            and fingerprint(reconstructed) == readme["before"]
            and readme["before"]["sha256"] == qualified["README.md"]
            and receipt["input_sha256"]["README.md"] == readme["after"]["sha256"],
            "Root README changed outside the unique reviewed count sentence")


def prepare_render(directory, producer_head):
    names = ("render-packet.json.gz", "render-receipt.json", "render-index.json")
    files = read_inventory(directory, names)
    index = decode(files["render-index.json"])
    receipt = decode(files["render-receipt.json"])
    packed = files["render-packet.json.gz"]
    require(len(packed) == index["gzip_bytes"] and fingerprint(packed)["sha256"] == index["gzip_sha256"],
            "Render packet transport hash differs")
    with gzip.GzipFile(fileobj=io.BytesIO(packed)) as stream:
        raw = stream.read(MAX_JSON + 1)
        require(len(raw) <= MAX_JSON and stream.read(1) == b"", "Oversized render packet")
    require(len(raw) == index["json_bytes"] and fingerprint(raw)["sha256"] == index["json_sha256"],
            "Render packet JSON hash differs")
    packet = decode(raw)
    require(packet["schema"] == index["schema"] == "continuation-homotopy-small-energy-render-packet-f15f/v3",
            "Unexpected combined render packet schema")
    require(packet["receipt"] == receipt and receipt["schema"] ==
            "continuation-homotopy-small-energy-frozen-render-f15f/v3", "Render receipt copies differ")
    require(receipt["proof_source_commit"] == SOURCE and receipt["input_commit"] == index["input_commit"] == producer_head,
            "Render producer/source identity differs")
    if os.environ.get("GITHUB_RUN_ID"):
        require(receipt["run_id"] == index["run_id"] == int(os.environ["GITHUB_RUN_ID"])
                and receipt["run_attempt"] == index["run_attempt"] == int(os.environ["GITHUB_RUN_ATTEMPT"]),
                "Render packet belongs to another workflow run or attempt")
    require(receipt["exit_code"] == 0 and receipt["command"] == ["python3", "blueprint/build.py"]
            and receipt["frozen_layout_unchanged"] is True
            and receipt["initial_checkout_clean"] is True
            and receipt["metadata_helper_sha256"] == METADATA_HELPER_SHA256
            and receipt["independent_final_publication_review_required"] is True,
            "Missing successful unchanged-builder/metadata/frozen-layout receipt")
    binary_inputs = {
        name: dict(zip(["bytes", "sha256", "git_blob_sha1"], EVIDENCE[name]))
        for name in (PREFIX + "packet.json.gz", PREFIX + "relay/relay.zip")
    }
    require(index["accepted_binary_inputs"] == receipt["accepted_binary_inputs"] == binary_inputs,
            "Precommitted accepted archive inputs differ")
    require(set(packet["files"]) == set(index["files"]) == set(PUBLISHED),
            "Unexpected metadata/generated/application-receipt inventory")
    result = {}
    for name in PUBLISHED:
        item = packet["files"][name]
        require(item["encoding"] == "base64", "Unexpected publication-file encoding")
        data = base64.b64decode(item["content"], validate=True)
        record = fingerprint(data)
        require(len(data) <= MAX_FILE and all(item[key] == value for key, value in record.items()),
                "Publication-file byte/hash mismatch: " + name)
        require(index["files"][name] == {key: value for key, value in item.items() if key != "content"},
                "Publication-file index mismatch: " + name)
        result[name] = data
    application_raw = result[APPLICATION_REVIEW]
    application = decode(application_raw)
    require(fingerprint(application_raw)["sha256"] == receipt["metadata_application_sha256"]
            and application == receipt["metadata_application"]
            and application["schema"] == "continuation-homotopy-small-energy-metadata-review-f15f/v1"
            and application["status"] == "applied"
            and application["action"] == "continuation-homotopies--parameter-small-energy"
            and application["proof_source_commit"] == SOURCE
            and application["metadata_base_commit"] == receipt["metadata_base_commit"]
            and application["acceptance_sha256"] == receipt["acceptance_sha256"],
            "Actual metadata application receipt differs")
    require(set(application["files"]) == set(METADATA)
            and set(receipt["metadata_before_sha256"]) == set(METADATA),
            "Metadata application inventory differs")
    for name in METADATA:
        actual = fingerprint(result[name])
        record = application["files"][name]
        require(record["before_sha256"] == receipt["metadata_before_sha256"][name]
                and record["after_bytes"] == actual["bytes"]
                and record["after_sha256"] == actual["sha256"]
                and record["after_git_blob_sha1"] == actual["git_blob_sha1"],
                "Applied metadata does not match the actual output: " + name)
    before = application["status_counts_before"]
    after = {**before, "open": before["open"] - 1, "proved": before["proved"] + 1}
    require(application["status_counts_after"] == receipt["status_counts"] == after
            and application["changed_node_ids"] == ["continuation-homotopies--parameter-small-energy"]
            and application["new_nodes"] == [] and application["new_edges"] == []
            and application["original_statement_assumptions_needs_unchanged"] is True
            and application["peer_nodes_and_fields_unchanged"] is True
            and application["frozen_layout_not_modified"] is True
            and application["node_count"] == receipt["node_count"]
            and application["edge_count"] == receipt["edge_count"],
            "Unreviewed action-count or graph change")
    require(set(receipt["changed_metadata_paths"]) == set(METADATA)
            and set(receipt["changed_generated_paths"]) <= set(GENERATED)
            and "blueprint/index.html" in receipt["changed_generated_paths"]
            and receipt["changed_documentation_paths"] ==
                (["README.md"] if receipt["root_readme_count_update"]["changed"] else [])
            and set(receipt["changed_tracked_paths"]) ==
                set(receipt["changed_metadata_paths"]) | set(receipt["changed_generated_paths"]) |\
                set(receipt["changed_documentation_paths"]),
            "Unexpected producer worktree change inventory")
    validate_live_publication(result, receipt, producer_head)
    result.update({PREFIX + "render/" + name: data for name, data in files.items()})
    return result


def upload_blob(raw):
    payload = json.dumps({"encoding": "base64", "content": base64.b64encode(raw).decode("ascii")}).encode()
    # This fixed POST is the program's sole network operation. No URL, method,
    # repository, ref, tree, commit, or PR target is accepted from input data.
    response = subprocess.check_output(
        ["gh", "api", "--method", "POST", "repos/" + REPOSITORY + "/git/blobs", "--input", "-"],
        input=payload)
    result = decode(response)
    expected = fingerprint(raw)["git_blob_sha1"]
    require(result["sha"] == expected, "GitHub returned a different content-addressed blob")
    return expected


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode", choices=tuple(BRANCHES))
    parser.add_argument("input_directory", type=Path)
    parser.add_argument("output_directory", type=Path)
    parser.add_argument("--check-only", action="store_true")
    parser.add_argument("--producer-head", help="Only for offline check-only validation")
    args = parser.parse_args()
    require(sys.flags.optimize == 0, "Run the reviewed helper without Python optimization")
    producer_head = args.producer_head if args.check_only else os.environ.get("GITHUB_SHA", "")
    require(bool(re.fullmatch(r"[0-9a-f]{40}", producer_head or "")), "Missing producer commit")
    if not args.check_only:
        require(args.producer_head is None and os.environ.get("GITHUB_REPOSITORY") == REPOSITORY
                and os.environ.get("GITHUB_EVENT_NAME") == "push"
                and os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCHES[args.mode]
                and os.environ.get("GITHUB_WORKFLOW_SHA") == producer_head,
                "Uploader is outside its reviewed support-branch push")
    files = prepare_evidence(args.input_directory) if args.mode == "evidence" else prepare_render(args.input_directory, producer_head)
    require(sum(len(data) for data in files.values()) <= 96 * 1024 * 1024, "Oversized upload batch")
    inventory = {name: fingerprint(data) for name, data in sorted(files.items())}
    # All local validation finishes before the first network write.
    receipt = {"schema": "continuation-homotopy-small-energy-unreferenced-blobs-f15f/v1",
               "mode": args.mode, "proof_source_commit": SOURCE, "producer_commit": producer_head,
               "run_id": os.environ.get("GITHUB_RUN_ID"), "run_attempt": os.environ.get("GITHUB_RUN_ATTEMPT"),
               "scope": "Transport only; no proof acceptance or ref/tree/commit/PR mutation",
               "files": inventory, "independent_publication_review_required": True,
               "check_only": args.check_only}
    if args.check_only:
        print(json.dumps(receipt, sort_keys=True))
        return
    require(not args.output_directory.exists(), "Refusing an existing output directory")
    for name, raw in sorted(files.items()):
        require(upload_blob(raw) == inventory[name]["git_blob_sha1"], "Uploaded blob differs")
    encoded = (json.dumps(receipt, sort_keys=True, indent=2) + "\n").encode()
    receipt_path = PREFIX + ("render/" if args.mode == "render" else "") + "blob-transport.json"
    receipt_record = fingerprint(encoded)
    require(upload_blob(encoded) == receipt_record["git_blob_sha1"], "Receipt blob differs")
    args.output_directory.mkdir(parents=True)
    (args.output_directory / "blob-transport.json").write_bytes(encoded)
    print("HOMOTOPY_F15F_UNREFERENCED_BLOBS " + json.dumps({"receipt_path": receipt_path,
          "receipt": receipt_record, "files": inventory}, sort_keys=True))


if __name__ == "__main__":
    main()

