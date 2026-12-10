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
PUBLISHED = METADATA + GENERATED + (APPLICATION_REVIEW,)
METADATA_HELPER_SHA256 = "dc70fe14283d73f186a4cdf8b38f8bd21de979eaa07f175eafe88e1eb7c1b756"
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
    require(packet["schema"] == index["schema"] == "continuation-homotopy-small-energy-render-packet-f15f/v2",
            "Unexpected combined render packet schema")
    require(packet["receipt"] == receipt and receipt["schema"] ==
            "continuation-homotopy-small-energy-frozen-render-f15f/v2", "Render receipt copies differ")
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
            and set(receipt["changed_tracked_paths"]) ==
                set(receipt["changed_metadata_paths"]) | set(receipt["changed_generated_paths"]),
            "Unexpected producer worktree change inventory")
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

