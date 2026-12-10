#!/usr/bin/env python3
"""Render one accepted action in the conservatively prepared live-main workspace.

The provider source, freshly pinned main, and derived local workspace are distinct.
This program verifies the clean local workspace, preserves accepted proof inputs,
applies the reviewed metadata helper, runs the unchanged normal builder and
exports complete bytes. It does not accept Lean evidence or write to GitHub.
"""
from __future__ import annotations

import base64
from collections import Counter
import gzip
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parents[3]
ACTION = "continuation-homotopies--parameter-small-energy"
PROOF_SOURCE = "0993efcbd2c0ee1918477c676b6c6db4fd7bb5b6"
BRANCH = "codex/homotopy-small-energy-render-20261210-f15f"
PACKET = "docs/validation/continuation-homotopy-small-energy-f15f/accepted-s2"
REVIEW_KEY = "continuationHomotopySmallEnergyF15f"
BUILDER_BLOB = "ab5c36853cf263b5d3e3b8d00fbec0909bb3b6f7"
ORIGINAL_NODE = "3a8ea8802aa4c46d78a832e05e522607f9186e1206b15f7a6b7436d16132a2bc"
GENERATED = ("blueprint/index.html", "blueprint/dependency_graph.svg",
             "blueprint/archived.html", "blueprint/bundled.html")
METADATA = ("blueprint/milestones.json", "blueprint/atomic/catalogue.json",
            "blueprint/evidence/complete-source-audit.json", "blueprint/math-references.json",
            "blueprint/README.md")
APPLICATION_REVIEW = PACKET + "/metadata-review.json"
PUBLICATION_INPUTS = (PACKET + "/acceptance.json",
                      PACKET + "/acceptance-before-live-publication.json",
                      PACKET + "/publication-live-main-review.json")
PUBLISHED = METADATA + GENERATED + (APPLICATION_REVIEW, "README.md") + PUBLICATION_INPUTS
SEED_ACCEPTANCE_SHA256 = "bd82a8656e396b16cd61802b2bbb4fe2b1972f737dc0405008f0dc377e200552"
METADATA_HELPER = "docs/validation/continuation-homotopy-small-energy-f15f/integrate_metadata.py"
METADATA_HELPER_SHA256 = "33ee3624c9cecd667fc14c854c8486ffad1d267aff579c3abb3fb1300886685b"
BINARY_EVIDENCE = {
    PACKET + "/packet.json.gz": {
        "bytes": 3082160,
        "sha256": "10cc6f27c4f6c7c963454f334c7e6b20003dcedbc5e70b370ca4d6ce18c455a8",
        "git_blob_sha1": "8e6f8009cda6b6447929f496a4620aedfbf29121"},
    PACKET + "/relay/relay.zip": {
        "bytes": 3947584,
        "sha256": "0afdff934f1a320565acfa80560b4874d37f77238045722592c7fe30f5eab1cf",
        "git_blob_sha1": "cd737bd3178ab7da6f785474874c35b56d2fdc75"},
}
PROTECTED = ("blueprint/build.py", "blueprint/organized_layout.py",
             "blueprint/template.html", "blueprint/archive_template.html",
             "blueprint/frozen.json", "blueprint/frozen_layout.json",
             "blueprint/frozen.lock.json", "blueprint/layout_areas.json",
             ".github/workflows/lean-ci.yml", "blueprint/coordination.md",
             "paper/v2_simplified_main/s2_flows_bridgeless_graphs.tex",
             "paper/v2_simplified_main/s2_flows_bridgeless_graphs.pdf",
             "blueprint/atomic/decisions.json", "blueprint/atomic/manifest.json",
             "blueprint/atomic/history/further-proof-reduction-7257-before.json",
             "leftover_plan.md")


def require(condition, message):
    if not condition:
        raise ValueError(message)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()


def read(name):
    path = Path(name)
    require(not path.is_absolute() and ".." not in path.parts and path.as_posix() == name,
            "Invalid repository path")
    path = ROOT / path
    require(path.is_file() and not path.is_symlink() and path.resolve().is_relative_to(ROOT),
            "Missing or redirected input: " + name)
    return path.read_bytes()


def git(*args):
    return subprocess.check_output(["git", *args], cwd=ROOT)


def old_json(commit, name):
    return json.loads(git("show", commit + ":" + name))


def node_digest(node):
    omitted = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    body = {key: value for key, value in node.items() if key not in omitted}
    return sha(json.dumps(body, ensure_ascii=False, sort_keys=True).encode())


def verify_binary(name, record):
    raw = read(name)
    require(len(raw) == record["bytes"] and sha(raw) == record["sha256"]
            and blob(raw) == record["git_blob_sha1"], "Accepted evidence archive changed: " + name)



def activate_workspace():
    """Verify provider identity and the exact local-only prepared workspace."""
    global ROOT
    provider_root = ROOT
    provider_head = git("rev-parse", "HEAD").decode().strip()
    require(provider_head == os.environ.get("GITHUB_SHA") == os.environ.get("GITHUB_WORKFLOW_SHA"),
            "Provider workflow and checkout are not the same source commit")
    require(not git("status", "--porcelain", "--untracked-files=no").strip(),
            "Provider checkout is dirty")
    provider_git_dir = Path(git("rev-parse", "--absolute-git-dir").decode().strip()).resolve()
    state_path = provider_git_dir / "f15f-live-preparation.json"
    require(state_path.is_file() and not state_path.is_symlink(), "Missing live preparation")
    preparation_raw = state_path.read_bytes()
    preparation = json.loads(preparation_raw)
    require(preparation["schema"] == "continuation-homotopy-small-energy-live-preparation-f15f/v1"
            and preparation["provider_source_commit"] == provider_head
            and preparation["original_seed_acceptance_sha256"] == SEED_ACCEPTANCE_SHA256
            and preparation["qualification_baseline_commit"] == "f2f858fc694796e90d930def19daf7d940044472"
            and preparation["workspace_commit_is_local_only"] is True
            and preparation["original_thirty_seven_reviews_preserved"] is True
            and preparation["all_thirty_one_original_source_bindings_verified"] is True
            and preparation["independent_final_publication_review_required"] is True,
            "Live preparation has another provider, accepted seed or qualification scope")
    require(sha((provider_root / (PACKET + "/acceptance.json")).read_bytes()) == SEED_ACCEPTANCE_SHA256,
            "Provider seed acceptance changed")
    expected_paths = {"acceptance_before_live_path": PUBLICATION_INPUTS[1],
                      "qualification_path": PUBLICATION_INPUTS[2],
                      "new_acceptance_path": PUBLICATION_INPUTS[0]}
    require(all(preparation[key] == value for key, value in expected_paths.items()),
            "Live publication input path differs")
    workspace = Path(preparation["workspace_path"])
    require(workspace.is_absolute() and workspace.is_dir() and not workspace.is_symlink(),
            "Missing or redirected local workspace")
    ROOT = workspace.resolve()
    require(ROOT != provider_root, "Live workspace must be separate from provider checkout")
    common = Path(git("rev-parse", "--git-common-dir").decode().strip())
    common = common.resolve() if common.is_absolute() else (ROOT / common).resolve()
    require(common == provider_git_dir, "Prepared workspace belongs to another repository")
    workspace_head = git("rev-parse", "HEAD").decode().strip()
    require(workspace_head == preparation["workspace_commit"]
            and git("rev-parse", "HEAD^{tree}").decode().strip() == preparation["workspace_tree"],
            "Derived local commit/tree differs")
    for key in ("workspace_commit", "workspace_tree", "live_main_commit", "provider_source_commit"):
        require(re.fullmatch(r"[0-9a-f]{40}", preparation[key]), "Invalid prepared Git identity")
    parents = git("show", "-s", "--format=%P", "HEAD").decode().split()
    require(parents == preparation["workspace_parents"] == [preparation["live_main_commit"]],
            "Local workspace has unreviewed ancestry")
    inventory = preparation["owned_overlay_inventory"]
    require(len({record["path"] for record in inventory}) == len(inventory),
            "Duplicate prepared overlay path")
    for record in inventory:
        raw = read(record["path"])
        require(record["mode"] == "100644" and len(raw) == record["bytes"]
                and sha(raw) == record["sha256"] and blob(raw) == record["git_blob_sha1"],
                "Prepared owned input differs: " + record["path"])
        require(git("rev-parse", "HEAD:" + record["path"]).decode().strip() == record["git_blob_sha1"],
                "Owned input is not the prepared committed object: " + record["path"])
    changed_from_main = git("diff", "--name-only", preparation["live_main_commit"], "HEAD").decode().splitlines()
    require(set(changed_from_main) == {record["path"] for record in inventory},
            "Prepared workspace changed an unowned main path")
    for name, digest in preparation["qualified_publication_input_hashes"].items():
        require(sha(read(name)) == digest, "Qualified publication input changed: " + name)
    require(sha(read(PUBLICATION_INPUTS[0])) == preparation["new_acceptance_sha256"]
            and sha(read(PUBLICATION_INPUTS[1])) == SEED_ACCEPTANCE_SHA256
            and sha(read(PUBLICATION_INPUTS[2])) == preparation["qualification_sha256"],
            "Prepared publication acceptance/archive/qualification differs")
    previous, current = (json.loads(read(name)) for name in (PUBLICATION_INPUTS[1], PUBLICATION_INPUTS[0]))
    mutable = {"metadata_base_commit", "metadata_base_files", "publication_control_files", "reviews", "publication_update"}
    require({k: v for k, v in current.items() if k not in mutable} ==
            {k: v for k, v in previous.items() if k not in mutable}
            and len(previous["source_files"]) == 31 and len(previous["reviews"]) == 37
            and current["reviews"][:37] == previous["reviews"] and len(current["reviews"]) == 39
            and {r["path"] for r in current["reviews"][37:]} == set(PUBLICATION_INPUTS[1:])
            and len({r["path"] for r in current["reviews"]}) == 39,
            "Live acceptance changed the existing mathematical/native decision or review prefix")
    return provider_head, workspace_head, preparation_raw, preparation


def correct_root_readme(before_counts, after_counts, nodes, edges, base):
    """Reconcile the unique live count sentence; preserve every other byte."""
    raw = read("README.md")
    require(raw == git("show", base + ":README.md"), "Root README differs from live main")
    text = raw.decode("utf-8")
    pattern = (r"The active blueprint has \*\*(\d+) actions and (\d+) arrows: "
               r"(\d+) Formalized, (\d+) Open and (\d+) Conditional\*\*\.")
    matches = [match for match in re.finditer(pattern, text)
               if int(match.group(1)) == nodes and int(match.group(2)) == edges]
    require(len(matches) == 1, "Missing or ambiguous active README headline")
    match = matches[0]
    displayed = dict(zip(("proved", "open", "conditional"), map(int, match.groups()[2:])))
    require(int(match.group(1)) == nodes and int(match.group(2)) == edges
            and sum(displayed.values()) == nodes,
            "Displayed README headline has another graph or invalid status totals")
    old = match.group(0)
    new = (f"The active blueprint has **{nodes} actions and {edges} arrows: "
           f"{after_counts.get('proved', 0)} Formalized, {after_counts.get('open', 0)} Open and "
           f"{after_counts.get('conditional', 0)} Conditional**.")
    old_bytes, new_bytes = old.encode(), new.encode()
    require(raw.count(old_bytes) == 1, "Ambiguous literal README headline")
    updated = raw.replace(old_bytes, new_bytes, 1)
    require(updated.replace(new_bytes, old_bytes, 1) == raw,
            "Root README changed outside the approved count sentence")
    (ROOT / "README.md").write_bytes(updated)
    def fingerprint(data):
        return {"bytes": len(data), "sha256": sha(data), "git_blob_sha1": blob(data)}
    return {"path": "README.md", "metadata_base_commit": base,
            "before": fingerprint(raw), "after": fingerprint(updated),
            "before_headline": old, "after_headline": new,
            "displayed_before_counts": displayed, "actual_before_counts": before_counts,
            "displayed_counts_were_current": all(
                displayed[key] == before_counts.get(key, 0) for key in displayed),
            "changed": updated != raw,
            "all_other_bytes_unchanged": True, "historical_peer_prose_untouched": True}


def main():
    require(sys.flags.optimize == 0, "Run the reviewed helper without Python optimization")
    require(os.environ.get("GITHUB_REPOSITORY") == "gexahedron/unit-vector-flows-lean",
            "Unexpected repository")
    require(os.environ.get("GITHUB_EVENT_NAME") == "push" and
            os.environ.get("GITHUB_REF") == "refs/heads/" + BRANCH,
            "This renderer is scoped to the owned branch push")
    provider_head, workspace_head, preparation_raw, preparation = activate_workspace()
    head = provider_head
    require(not git("status", "--porcelain", "--untracked-files=no").strip(),
            "Prepared local workspace is dirty")
    require(not git("ls-files", "--", APPLICATION_REVIEW).strip()
            and not (ROOT / APPLICATION_REVIEW).exists()
            and not (ROOT / APPLICATION_REVIEW).is_symlink(),
            "Actual metadata application receipt must be generated fresh, not tracked or preexisting")
    for name, record in BINARY_EVIDENCE.items():
        require(git("rev-parse", "HEAD:" + name).decode().strip() == record["git_blob_sha1"],
                "Accepted archive is not the exact committed input: " + name)
        verify_binary(name, record)
    acceptance_path = PACKET + "/acceptance.json"
    acceptance_raw = read(acceptance_path)
    accepted = json.loads(acceptance_raw)
    require(accepted["status"] == "accepted" and accepted["action"] == ACTION and
            accepted["proof_source_commit"] == PROOF_SOURCE,
            "Missing exact independently accepted proof scope")
    validation = accepted["validation"]
    expected = {"fresh_owned_roots": 22, "implementation_origins": 21,
                "public_heads": 135, "origin_declarations": 433, "private_declarations": 234}
    require(all(validation[key] == value for key, value in expected.items()),
            "Accepted fresh/audit scope differs")
    require(set(validation["recursive_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}
            and validation["final_type_sha256"] ==
            "d88aaf0f2c985782746bfbea2ada896e02445855515aa26b1aef77851c1f57f3",
            "Accepted axiom or final compiled-type identity differs")
    records = accepted["source_files"]
    require(len(records) == 31 and len({r["path"] for r in records}) == 31,
            "Incomplete accepted source/control inventory")
    require(sum("verification_path" in r for r in records) == 1,
            "Exactly the historical producer workflow must have a verification path")
    for record in records:
        verification_path = record.get("verification_path", record["path"])
        if "verification_path" in record:
            require(record["path"] == ".github/workflows/lean-ci.yml" and
                    verification_path == PACKET + "/producer/lean-ci.yml",
                    "Unexpected historical source relocation")
        raw = read(verification_path)
        require(len(raw) == record["bytes"] and sha(raw) == record["sha256"] and
                blob(raw) == record["git_blob_sha1"], "Accepted input changed: " + record["path"])
    controls = accepted["publication_control_files"]
    require(len(controls) == 1 and controls[0]["path"] == ".github/workflows/lean-ci.yml",
            "Unexpected publication workflow binding")
    control = controls[0]
    current_workflow = read(control["path"])
    require(len(current_workflow) == control["bytes"] and sha(current_workflow) == control["sha256"]
            and blob(current_workflow) == control["git_blob_sha1"], "Publication workflow changed")
    for review in accepted["reviews"]:
        require(sha(read(review["path"])) == review["sha256"],
                "Independent review changed: " + review["path"])
    require(blob(read("blueprint/build.py")) == BUILDER_BLOB, "Normal builder source changed")
    base = accepted["metadata_base_commit"]
    require(re.fullmatch(r"[0-9a-f]{40}", base)
            and base == preparation["live_main_commit"], "Invalid or mismatched live metadata base")
    publication_input_hashes = {name: sha(read(name)) for name in PUBLICATION_INPUTS}
    # A shallow read-only checkout needs this one reviewed ancestor for exact
    # peer-record comparison. No branch or worktree content is changed here.
    subprocess.run(["git", "fetch", "--no-tags", "--filter=blob:none", "--depth=1", "origin", base],
                   cwd=ROOT, check=True)
    protected = {name: sha(read(name)) for name in PROTECTED}
    for name in PROTECTED:
        require(sha(git("show", base + ":" + name)) == protected[name],
                "Unreviewed builder/layout change: " + name)
    require(sha(read(METADATA_HELPER)) == METADATA_HELPER_SHA256,
            "Reviewed metadata helper changed")
    before_metadata = {name: sha(read(name)) for name in METADATA}
    before_nodes = old_json(base, "blueprint/milestones.json")["nodes"]
    before_counts = dict(Counter(n["status"] for n in before_nodes))
    applied = subprocess.run([sys.executable, str(ROOT / METADATA_HELPER), "--apply"],
                             cwd=ROOT, capture_output=True, text=True)
    require(applied.returncode == 0,
            "Reviewed metadata application failed:\n" + applied.stdout + applied.stderr)
    require(not applied.stderr, "Unexpected metadata application diagnostic: " + applied.stderr)
    print(applied.stdout, end="", flush=True)
    application_raw = read(APPLICATION_REVIEW)
    application = json.loads(application_raw)
    require(application["schema"] == "continuation-homotopy-small-energy-metadata-review-f15f/v1"
            and application["status"] == "applied" and application["action"] == ACTION
            and application["proof_source_commit"] == PROOF_SOURCE
            and application["metadata_base_commit"] == base
            and application["acceptance_sha256"] == sha(acceptance_raw)
            and application["original_node_sha256"] == ORIGINAL_NODE,
            "Actual metadata application receipt has another scope")
    require(set(application["files"]) == set(METADATA),
            "Actual metadata receipt inventory differs")
    for name in METADATA:
        raw = read(name)
        record = application["files"][name]
        require(record["before_sha256"] == before_metadata[name]
                and record["after_sha256"] == sha(raw)
                and record["after_git_blob_sha1"] == blob(raw)
                and record["after_bytes"] == len(raw),
                "Actual applied metadata bytes differ from receipt: " + name)
    applied_changes = git("diff", "--name-only").decode().splitlines()
    require(set(applied_changes) == set(METADATA)
            and not git("diff", "--cached", "--name-only").strip(),
            "Metadata helper changed a file or index outside its five-file scope")
    current_nodes = None
    for name in ("blueprint/milestones.json", "blueprint/atomic/catalogue.json"):
        before, after = old_json(base, name), json.loads(read(name))
        original = next(n for n in before["nodes"] if n["id"] == ACTION)
        current = next(n for n in after["nodes"] if n["id"] == ACTION)
        require(node_digest(original) == ORIGINAL_NODE and original["status"] == "open"
                and current["status"] == "proved", "Wrong original-action status transition")
        require(application["new_node_sha256"] == node_digest(current),
                "Actual metadata receipt has another updated action")
        editable = {"status", "files", "evidence"}
        require({k: v for k, v in original.items() if k not in editable} ==
                {k: v for k, v in current.items() if k not in editable},
                "Original statement, assumptions, witnesses or prerequisite arrows changed")
        if name.endswith("milestones.json"):
            current_nodes = after["nodes"]
        restored = dict(after)
        restored["nodes"] = [original if n["id"] == ACTION else n for n in after["nodes"]]
        require(restored == before, "A peer action or unrelated catalogue field changed")
    source_audit_path = "blueprint/evidence/complete-source-audit.json"
    old_audit, audit = old_json(base, source_audit_path), json.loads(read(source_audit_path))
    for key, value in old_audit.items():
        if key not in {"activeContracts", "sourceSha256", "statusCounts", REVIEW_KEY}:
            require(audit[key] == value, "Unrelated source-audit field changed: " + key)
    require(set(audit) == set(old_audit) | {REVIEW_KEY}, "Unexpected source-audit record")
    require(set(audit["activeContracts"]) == set(old_audit["activeContracts"]),
            "Action inventory changed")
    for key, value in old_audit["activeContracts"].items():
        if key != ACTION:
            require(audit["activeContracts"][key] == value, "Peer source review changed: " + key)
    for name, digest in old_audit["sourceSha256"].items():
        require(audit["sourceSha256"][name] == digest, "Historical source fingerprint changed: " + name)
    require(audit["statusCounts"] == dict(Counter(n["status"] for n in current_nodes)),
            "Status counts do not match the reviewed graph")
    references_path = "blueprint/math-references.json"
    old_references, references = old_json(base, references_path), json.loads(read(references_path))
    restored_references = json.loads(json.dumps(references))
    restored_references["nodes"][ACTION] = old_references["nodes"][ACTION]
    require(restored_references == old_references, "Peer mathematical references changed")
    expected_counts = {**before_counts, "open": before_counts["open"] - 1,
                       "proved": before_counts["proved"] + 1}
    require(audit["statusCounts"] == expected_counts
            and application["status_counts_before"] == before_counts
            and application["status_counts_after"] == expected_counts
            and application["changed_node_ids"] == [ACTION]
            and application["new_nodes"] == [] and application["new_edges"] == []
            and application["original_statement_assumptions_needs_unchanged"] is True
            and application["peer_nodes_and_fields_unchanged"] is True
            and application["frozen_layout_not_modified"] is True
            and application["node_count"] == len(current_nodes)
            and application["edge_count"] == sum(len(n["needs"]) for n in current_nodes),
            "Actual metadata application has an unreviewed status or graph delta")
    readme_update = correct_root_readme(before_counts, expected_counts,
        len(current_nodes), sum(len(n["needs"]) for n in current_nodes), base)
    input_hashes = {r.get("verification_path", r["path"]): r["sha256"] for r in records}
    input_hashes.update({r["path"]: r["sha256"] for r in accepted["reviews"]})
    input_hashes.update(protected)
    input_hashes.update(publication_input_hashes)
    for name in (acceptance_path, *METADATA, APPLICATION_REVIEW, METADATA_HELPER,
                 "blueprint/atomic/manifest.json", "README.md"):
        input_hashes[name] = sha(read(name))
    before_outputs = {name: sha(read(name)) for name in GENERATED}
    command = [sys.executable, "blueprint/build.py"]
    built = subprocess.run(command, cwd=ROOT, capture_output=True, text=True)
    require(built.returncode == 0, "Normal blueprint build failed:\n" + built.stdout + built.stderr)
    require(not built.stderr, "Unexpected blueprint builder diagnostic: " + built.stderr)
    print(built.stdout, end="", flush=True)
    for name, digest in input_hashes.items():
        require(sha(read(name)) == digest, "Builder changed a protected input: " + name)
    changed = git("diff", "--name-only").decode().splitlines()
    documentation_paths = ["README.md"] if readme_update["changed"] else []
    require(set(changed) <= set(METADATA + GENERATED + tuple(documentation_paths))
            and set(METADATA + tuple(documentation_paths)) <= set(changed) and "blueprint/index.html" in changed
            and not git("diff", "--cached", "--name-only").strip(),
            "Normal builder changed a file or index outside the exact publication scope")
    receipt = {"schema": "continuation-homotopy-small-energy-frozen-render-f15f/v3",
        "scope": "Conservatively qualify live main, preserve accepted proof, apply one action and run the unchanged frozen builder; no Lean execution or GitHub mutation",
        "input_commit": head, "workspace_commit": workspace_head,
        "workspace_tree": preparation["workspace_tree"],
        "live_preparation": preparation, "live_preparation_sha256": sha(preparation_raw),
        "metadata_base_commit": base, "proof_source_commit": PROOF_SOURCE,
        "run_id": int(os.environ["GITHUB_RUN_ID"]), "run_attempt": int(os.environ["GITHUB_RUN_ATTEMPT"]),
        "command": ["python3", "blueprint/build.py"], "exit_code": 0, "stdout": built.stdout,
        "acceptance_sha256": sha(acceptance_raw), "input_sha256": input_hashes,
        "seed_acceptance_sha256": SEED_ACCEPTANCE_SHA256,
        "publication_input_sha256": publication_input_hashes,
        "root_readme_count_update": readme_update,
        "metadata_application_sha256": sha(application_raw),
        "metadata_application": application, "metadata_before_sha256": before_metadata,
        "accepted_binary_inputs": BINARY_EVIDENCE,
        "initial_checkout_clean": True, "metadata_helper_sha256": METADATA_HELPER_SHA256,
        "frozen_layout_unchanged": True, "peer_actions_unchanged": len(current_nodes) - 1,
        "node_count": len(current_nodes), "edge_count": sum(len(n["needs"]) for n in current_nodes),
        "status_counts": audit["statusCounts"],
        "changed_generated_paths": [name for name in changed if name in GENERATED],
        "changed_metadata_paths": applied_changes,
        "changed_documentation_paths": documentation_paths, "changed_tracked_paths": changed,
        "before_generated_sha256": before_outputs, "independent_final_publication_review_required": True}
    files = {}
    for name in PUBLISHED:
        raw = read(name)
        files[name] = {"bytes": len(raw), "sha256": sha(raw), "git_blob_sha1": blob(raw),
                       "encoding": "base64", "content": base64.b64encode(raw).decode()}
    packet = {"schema": "continuation-homotopy-small-energy-render-packet-f15f/v3",
              "receipt": receipt, "files": files}
    packet_raw = json.dumps(packet, ensure_ascii=False, sort_keys=True, separators=(",", ":")).encode()
    packed = gzip.compress(packet_raw, compresslevel=9, mtime=0)
    output = Path(__file__).resolve().parents[3] / ".homotopy-blueprint-f15f"
    output.mkdir(exist_ok=False)
    (output / "render-packet.json.gz").write_bytes(packed)
    (output / "render-receipt.json").write_text(json.dumps(receipt, ensure_ascii=False, sort_keys=True, indent=2) + "\n")
    index = {"schema": packet["schema"], "input_commit": head, "run_id": receipt["run_id"],
             "run_attempt": receipt["run_attempt"], "gzip_bytes": len(packed), "gzip_sha256": sha(packed),
             "json_bytes": len(packet_raw), "json_sha256": sha(packet_raw),
             "accepted_binary_inputs": BINARY_EVIDENCE,
             "files": {name: {k: v for k, v in item.items() if k != "content"} for name, item in files.items()}}
    (output / "render-index.json").write_text(json.dumps(index, sort_keys=True, indent=2) + "\n")
    print("HOMOTOPY_BLUEPRINT_F15F_INDEX " + json.dumps(index, sort_keys=True), flush=True)
    print("HOMOTOPY_BLUEPRINT_F15F_RECEIPT " + json.dumps(receipt, sort_keys=True), flush=True)


if __name__ == "__main__":
    main()


