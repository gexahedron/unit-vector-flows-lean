#!/usr/bin/env python3
"""Publish only the accepted compact-path-arcs action; dry-run unless --apply.

The coordinator supplies acceptance JSON after mathematical, compiler, axiom,
original-contract, and evidence acceptance. This script publishes that decision;
it does not establish proof acceptance.

Required JSON fields:
  action, receipt_path, evidence, source_sha256,
  review_basis, source_checks, review_scope

Only the target node in milestones and the atomic catalogue, the matching
activeContracts entry, and its source fingerprints may change. Frozen geometry,
all peer records, and historical source-audit statistics remain untouched.
"""
import argparse
import copy
import hashlib
import importlib.util
import json
import os
import re
import sys
import tempfile
from collections import Counter
from pathlib import Path

ACTION = "generic-topology--compact-path-arcs"
EXPECTED = {
    "id": ACTION,
    "statement": (
        "For Hausdorff Y locally homeomorphic to open real subsets, any continuous "
        "h:[a,b]->Y with a<b and distinct endpoint values has a continuous injective "
        "alpha:[0,1]->Y joining those endpoint values whose image is contained in h([a,b])."
    ),
    "needs": [],
    "assumptions": (
        "Only contained arc image, not equality with the full old image. Coincident "
        "endpoints are a degenerate point case. No classification of one-manifolds is assumed."
    ),
}
OWNED_SOURCES = (
    "JainFirst/Topology/CompactPathArcsBasic.lean",
    "JainFirst/Topology/CompactPathArcsLocal.lean",
    "JainFirst/Topology/CompactPathArcs.lean",
    "JainFirst/Topology/CompactPathArcsAudit.lean",
)
REVIEWED_BUILD_SHA256 = "fc093a10268a451ec0e5d98912535f4ea27e91b7c8b273bc45603151d57d8eb3"
MILESTONES = "blueprint/milestones.json"
CATALOGUE = "blueprint/atomic/catalogue.json"
SOURCE_AUDIT = "blueprint/evidence/complete-source-audit.json"


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def digest_bytes(content):
    return hashlib.sha256(content).hexdigest()


def digest(path):
    return digest_bytes(path.read_bytes())


def encode(document):
    return (json.dumps(document, ensure_ascii=False, indent=2) + "\n").encode("utf-8")


def unique_node(document, label):
    matches = [(index, node) for index, node in enumerate(document["nodes"])
               if node["id"] == ACTION]
    require(len(matches) == 1, f"Expected exactly one target node in {label}.")
    ids = [node["id"] for node in document["nodes"]]
    require(len(ids) == len(set(ids)), f"Duplicate node IDs in {label}.")
    return matches[0]


def check_node_document_delta(before, after, label):
    require(
        {key: value for key, value in before.items() if key != "nodes"} ==
        {key: value for key, value in after.items() if key != "nodes"},
        f"Non-node metadata would change in {label}.",
    )
    require(
        [node["id"] for node in before["nodes"]] ==
        [node["id"] for node in after["nodes"]],
        f"Node inventory or ordering would change in {label}.",
    )
    for previous, current in zip(before["nodes"], after["nodes"]):
        if previous["id"] != ACTION:
            require(previous == current, f"Peer node changed in {label}: {previous['id']}")
            continue
        changed_keys = {key for key in set(previous) | set(current)
                        if previous.get(key) != current.get(key)}
        require(changed_keys <= {"status", "files", "evidence"},
                f"A mathematical contract or dependency would change in {label}.")


def apply_payloads(paths, original_bytes, payloads):
    """Prepare all files, recheck the read snapshot, then replace only changed files."""
    staged = {}
    written = []
    try:
        for name, payload in payloads.items():
            if payload == original_bytes[name]:
                continue
            with tempfile.NamedTemporaryFile(
                dir=paths[name].parent, prefix=".compact-path-arcs-", delete=False
            ) as handle:
                handle.write(payload)
                temporary = Path(handle.name)
            os.chmod(temporary, paths[name].stat().st_mode & 0o777)
            staged[name] = temporary
        for name, path in paths.items():
            require(path.read_bytes() == original_bytes[name],
                    f"Concurrent metadata change detected; retry on a current checkout: {name}")
        for name, temporary in staged.items():
            temporary.replace(paths[name])
            written.append(name)
    except BaseException:
        for name in reversed(written):
            # Do not overwrite another writer if this isolated checkout was shared.
            if paths[name].read_bytes() == payloads[name]:
                paths[name].write_bytes(original_bytes[name])
        raise
    finally:
        for temporary in staged.values():
            temporary.unlink(missing_ok=True)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("repo", type=Path)
    parser.add_argument("accepted_update", type=Path)
    parser.add_argument("--apply", action="store_true")
    args = parser.parse_args()
    root = args.repo.resolve()
    blueprint = root / "blueprint"

    def repo_file(name):
        require(isinstance(name, str) and name and not Path(name).is_absolute(),
                f"Expected a repository-relative file path: {name!r}")
        path = (root / name).resolve()
        require(path.is_relative_to(root) and path.is_file(),
                f"Missing or out-of-repository file: {name}")
        return path

    update = json.loads(args.accepted_update.read_text(encoding="utf-8"))
    require(update.get("action") == ACTION,
            "This publisher accepts only the compact-path-arcs action.")
    receipt_rel = update["receipt_path"]
    receipt = repo_file(receipt_rel)
    evidence = update["evidence"]
    require(isinstance(evidence, str) and evidence.strip() and receipt_rel in evidence,
            "Evidence prose must refer to the accepted receipt path.")
    sources = update["source_sha256"]
    require(isinstance(sources, dict) and set(sources) == set(OWNED_SOURCES),
            "Exact accepted hashes for the three arc implementations and their audit are required.")
    for name in OWNED_SOURCES:
        require(isinstance(sources[name], str) and
                re.fullmatch(r"[0-9a-f]{64}", sources[name]),
                f"Invalid accepted SHA256 for {name}.")
        require(digest(repo_file(name)) == sources[name],
                f"Source differs from accepted bytes: {name}")

    review_basis = update["review_basis"]
    require(isinstance(review_basis, list) and review_basis and
            all(isinstance(item, str) and item.strip() for item in review_basis),
            "review_basis must be a nonempty list of existing review/receipt paths.")
    require(len(review_basis) == len(set(review_basis)), "Duplicate review_basis paths.")
    review_basis_hashes = {name: digest(repo_file(name)) for name in review_basis}
    source_checks = update["source_checks"]
    require(isinstance(source_checks, list) and source_checks and
            all(isinstance(check, dict) and isinstance(check.get("path"), str)
                and check["path"] for check in source_checks),
            "source_checks must be a nonempty list of source-check records with path fields.")
    for check in source_checks:
        repo_file(check["path"])
    review_scope = update["review_scope"]
    require(isinstance(review_scope, str) and review_scope.strip(),
            "review_scope must be a nonempty description of this exact acceptance.")

    paths = {name: repo_file(name) for name in (MILESTONES, CATALOGUE, SOURCE_AUDIT)}
    original_bytes = {name: path.read_bytes() for name, path in paths.items()}
    old = {name: json.loads(raw.decode("utf-8")) for name, raw in original_bytes.items()}
    for name in paths:
        require(encode(old[name]) == original_bytes[name],
                f"Unexpected JSON formatting; review before rewriting {name}.")
    new = copy.deepcopy(old)
    milestone_index, old_node = unique_node(old[MILESTONES], MILESTONES)
    catalogue_index, catalogue_node = unique_node(old[CATALOGUE], CATALOGUE)
    require(old_node == catalogue_node, "Current target differs between milestones and catalogue.")
    for key, value in EXPECTED.items():
        require(old_node.get(key) == value, f"Original contract changed; re-review required: {key}")
    require(old_node["status"] in {"open", "proved"},
            "Unexpected target status; do not overwrite concurrent work.")
    node = new[MILESTONES]["nodes"][milestone_index]
    node["status"] = "proved"
    node["files"] = list(dict.fromkeys(node.get("files", []) + list(OWNED_SOURCES)))
    node["evidence"] = evidence
    require(old_node["status"] != "proved" or node == old_node,
            "Target is already proved with different publication data; reconcile separately.")
    new[CATALOGUE]["nodes"][catalogue_index] = copy.deepcopy(node)

    build_path = repo_file("blueprint/build.py")
    require(digest(build_path) == REVIEWED_BUILD_SHA256,
            "blueprint/build.py changed after publisher review; re-review its validation rules.")
    sys.dont_write_bytecode = True
    spec = importlib.util.spec_from_file_location("compact_path_arcs_blueprint_validator", build_path)
    require(spec is not None and spec.loader is not None, "Cannot load unchanged blueprint validator.")
    build = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(build)
    require(old[MILESTONES]["meta"].get("sourceAudit") == "evidence/complete-source-audit.json",
            "The active source-audit path changed; re-review the publication target.")

    audit = new[SOURCE_AUDIT]
    old_contracts = old[SOURCE_AUDIT]["activeContracts"]
    require(ACTION in old_contracts, "Current source audit has no target action contract.")
    contract = audit["activeContracts"][ACTION]
    contract["nodeSha256"] = build.reviewed_action_digest(node)
    contract["reviewBasis"] = copy.deepcopy(review_basis)
    contract["sourceChecks"] = copy.deepcopy(source_checks)
    contract["scope"] = review_scope

    needed_sources = set(node["files"]) | {check["path"] for check in source_checks}
    old_hashes = old[SOURCE_AUDIT]["sourceSha256"]
    for name in sorted(needed_sources):
        actual = digest(repo_file(name))
        if name in old_hashes and name not in OWNED_SOURCES:
            require(old_hashes[name] == actual,
                    f"Previously recorded non-owned source drift; do not silently rebind: {name}")
        audit["sourceSha256"][name] = actual
    require(all(audit["sourceSha256"][name] == sources[name] for name in OWNED_SOURCES),
            "Accepted source fingerprints changed during preparation.")

    check_node_document_delta(old[MILESTONES], new[MILESTONES], MILESTONES)
    check_node_document_delta(old[CATALOGUE], new[CATALOGUE], CATALOGUE)
    candidates = {entry["id"]: entry for entry in new[CATALOGUE]["nodes"]}
    require(all(entry == candidates.get(entry["id"]) for entry in new[MILESTONES]["nodes"]),
            "An active catalogue entry differs from its milestone; reconcile that action separately.")
    require(
        {key: value for key, value in old[SOURCE_AUDIT].items()
         if key not in {"activeContracts", "sourceSha256"}} ==
        {key: value for key, value in audit.items()
         if key not in {"activeContracts", "sourceSha256"}},
        "Historical or global source-audit records would change.",
    )
    require(set(old_contracts) == set(audit["activeContracts"]),
            "The source-audit action inventory would change.")
    require(all(value == audit["activeContracts"][key]
                for key, value in old_contracts.items() if key != ACTION),
            "A peer source-review contract would change.")
    contract_keys = {key for key in set(old_contracts[ACTION]) | set(contract)
                     if old_contracts[ACTION].get(key) != contract.get(key)}
    require(contract_keys <= {"nodeSha256", "reviewBasis", "sourceChecks", "scope"},
            "An unrelated target review field would change.")
    require(set(old_hashes) <= set(audit["sourceSha256"]),
            "Existing source fingerprints would be removed.")
    changed_hashes = {name for name, value in audit["sourceSha256"].items()
                      if old_hashes.get(name) != value}
    require(changed_hashes <= needed_sources,
            "A source fingerprint outside this action would change.")

    # Use the unchanged validator's exact digest and checks. The prospective
    # audit lives in a temporary directory; ROOT still points to actual sources.
    build.validate_action_inputs(copy.deepcopy(new[MILESTONES]))
    with tempfile.TemporaryDirectory(prefix="compact-path-arcs-preview-") as directory:
        staged_blueprint = Path(directory)
        staged_audit = staged_blueprint / "evidence/complete-source-audit.json"
        staged_audit.parent.mkdir(parents=True)
        staged_audit.write_bytes(encode(audit))
        original_here = build.HERE
        try:
            build.HERE = staged_blueprint
            build.validate_source_review(copy.deepcopy(new[MILESTONES]))
        finally:
            build.HERE = original_here

    lock_path = repo_file("blueprint/frozen.lock.json")
    lock = json.loads(lock_path.read_text(encoding="utf-8"))
    protected_names = {"blueprint/build.py", "blueprint/frozen.lock.json"} | {
        "blueprint/" + name for name in lock["files"]
    }
    protected = {name: digest(repo_file(name)) for name in sorted(protected_names)}
    # fixed_graph is read-only: it checks all frozen hashes, inventory, positions
    # and old edge geometry while calculating prospective status styling.
    build.fixed_graph(copy.deepcopy(new[MILESTONES]))

    payloads = {name: encode(document) for name, document in new.items()}
    changes = {name: {"before_sha256": digest_bytes(original_bytes[name]),
                      "after_sha256": digest_bytes(payload)}
               for name, payload in payloads.items() if payload != original_bytes[name]}
    if args.apply:
        apply_payloads(paths, original_bytes, payloads)
    require(all(digest(repo_file(name)) == value for name, value in protected.items()),
            "A protected validator or frozen-layout file changed concurrently.")
    summary = {
        "mode": "apply" if args.apply else "dry-run",
        "action": ACTION,
        "changed_node_ids": [ACTION] if node != old_node else [],
        "changed_files": changes,
        "before": dict(Counter(entry["status"] for entry in old[MILESTONES]["nodes"])),
        "after": dict(Counter(entry["status"] for entry in new[MILESTONES]["nodes"])),
        "receipt_path": receipt_rel,
        "receipt_sha256": digest(receipt),
        "review_basis_sha256": review_basis_hashes,
        "accepted_source_sha256": sources,
        "changed_source_fingerprints": sorted(changed_hashes),
        "target_review_node_sha256": contract["nodeSha256"],
        "statement_assumptions_needs_preserved": True,
        "peer_nodes_contracts_and_global_metadata_preserved": True,
        "historical_source_audit_statistics_preserved": True,
        "frozen_files_and_validator_sha256": protected,
        "prospective_checks": [
            "all active catalogue nodes equal milestones",
            "unchanged validate_action_inputs",
            "unchanged validate_source_review with staged prospective audit and actual sources",
            "unchanged fixed_graph with original frozen geometry",
        ],
        "next_step": "Run the unchanged blueprint/build.py without --freeze or --relayout; review rendered changes."
    }
    print(json.dumps(summary, ensure_ascii=False, indent=2))


if __name__ == "__main__":
    main()

