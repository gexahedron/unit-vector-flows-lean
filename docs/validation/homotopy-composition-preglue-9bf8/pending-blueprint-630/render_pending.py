#!/usr/bin/env python3
"""Render one unpublished composition-preglue proposal on a pinned source snapshot.

This runs the unchanged ordinary blueprint builder, not Lean. It neither writes
Git references nor grants compiler, audit, mathematical, or publication acceptance.
"""
import argparse
from collections import Counter
import copy
import difflib
import gzip
import hashlib
import json
from pathlib import Path
import shutil
import subprocess
import sys

REF = "63059797f4d0c3bce619ba41c3ae927948f96889"
ACTION = "continuation-homotopies--composition-preglue"
PACKET = "homotopyCompositionPreglue9bf8"
HISTORY = "blueprint/atomic/history/homotopy-composition-preglue-9bf8-before.json"
REVIEW = "docs/validation/homotopy-composition-preglue-9bf8/original-contract-review.md"
REVIEW_BLOB = "0b6bf4b3674dab63cb36560d1d2e6b70df7c8c8b"
PREFIX = "JainFirst/Unconditional/HomotopyCompositionPreglue/"
PROOFS = {
    PREFIX + "Generic.lean": "0f39ec88113450d4bb8c850d68e0d62434c2cf8d",
    PREFIX + "Tracks.lean": "e458459303718dd7d1df54b309fe720cdb4c3e75",
    PREFIX + "Selected.lean": "8b18948e08a3173d43994f243bafca73e9c96500",
    PREFIX + "Main.lean": "3d65019b2f7aced3c7d1bbf2e0f983d4b86bd1e1",
    PREFIX + "Audit.lean": "76c49c2d79b84642b062d91344f6bba11ace2f81",
}
METADATA = ("blueprint/milestones.json", "blueprint/atomic/catalogue.json",
            "blueprint/evidence/complete-source-audit.json")
GENERATED = ("blueprint/index.html", "blueprint/dependency_graph.svg",
             "blueprint/archived.html", "blueprint/bundled.html")

def sha(data):
    return hashlib.sha256(data).hexdigest()

def git_blob(data):
    return hashlib.sha1(b"blob " + str(len(data)).encode() + b"\0" + data).hexdigest()

def dump(value):
    return (json.dumps(value, ensure_ascii=False, indent=2) + "\n").encode()

def action_digest(node):
    generated = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    clean = {key: value for key, value in node.items() if key not in generated}
    return sha(json.dumps(clean, ensure_ascii=False, sort_keys=True).encode())

def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--source", type=Path, required=True)
    parser.add_argument("--inventory", type=Path, required=True)
    parser.add_argument("--proposal", type=Path, required=True)
    parser.add_argument("--output", type=Path, required=True)
    args = parser.parse_args()
    root = args.source.resolve()
    out = args.output.resolve()
    assert not out.exists(), "Use a fresh private output directory"
    assert not out.is_relative_to(root), "Evidence must stay outside the source snapshot"
    proposal_bytes = args.proposal.read_bytes()
    proposal = json.loads(proposal_bytes)
    assert git_blob(proposal_bytes) == "2f8e0226876b8821d43407fc12da8fd6969eddb0"
    assert proposal["action"] == ACTION and proposal["source_head"] == REF
    assert proposal["publication_allowed"] is False
    assert proposal["before_counts"] == {"proved": 610, "open": 128, "conditional": 10}
    inventory = json.loads(args.inventory.read_bytes())
    # Hydration already verifies every body against the immutable 630 Git tree.
    # Recheck all selected bodies before applying the pending local proposal.
    for name, record in inventory.items():
        data = (root / name).read_bytes()
        assert sha(data) == record["sha256"] and git_blob(data) == record["sha"], name
    assert git_blob((root / REVIEW).read_bytes()) == REVIEW_BLOB
    for name, expected in PROOFS.items():
        assert git_blob((root / name).read_bytes()) == expected, name

    before_bytes = {name: (root / name).read_bytes() for name in METADATA}
    before = {name: json.loads(data) for name, data in before_bytes.items()}
    milestones = copy.deepcopy(before[METADATA[0]])
    catalogue = copy.deepcopy(before[METADATA[1]])
    audit = copy.deepcopy(before[METADATA[2]])
    original = proposal["original_node"]
    proposed = proposal["proposed_node"]
    assert original["status"] == "open" and proposed["status"] == "conditional"
    assert {key for key in original | proposed if original.get(key) != proposed.get(key)} == {
        "status", "files", "evidence", "conditionalOn"}
    for field in proposal["preserved_fields"]:
        assert original[field] == proposed[field], field
    assert original["needs"] == [
        "continuation-analysis--parameter-data", "continuation-regularity",
        "continuation-analysis--end-jets", "continuation-maps--finite-counts"]
    assert [entry["node"] for entry in proposed["conditionalOn"]] == [
        "continuation-maps--finite-counts"]
    assert proposed["files"] == original["files"] + list(PROOFS)
    for data in (milestones, catalogue):
        matches = [index for index, node in enumerate(data["nodes"]) if node["id"] == ACTION]
        assert len(matches) == 1 and data["nodes"][matches[0]] == original
        data["nodes"][matches[0]] = copy.deepcopy(proposed)
    assert dict(Counter(n["status"] for n in before[METADATA[0]]["nodes"])) == proposal["before_counts"]
    assert PACKET not in catalogue.get("sourceEvidence", {})
    assert audit["activeContracts"][ACTION]["nodeSha256"] == action_digest(original)
    assert not (root / HISTORY).exists()
    history = {
        "sourceCommit": REF, "baseMain": proposal["base_main"],
        "action": original, "sourceReview": audit["activeContracts"][ACTION],
        "publicationAllowed": False,
        "purpose": "Original record retained by an unpublished status/evidence proposal."
    }
    history_bytes = dump(history)
    records = [{
        "path": name, "sourceSha256": sha((root / name).read_bytes()),
        "activeSupport": [ACTION]
    } for name in PROOFS]
    catalogue.setdefault("sourceEvidence", {})[PACKET] = {
        "action": ACTION, "status": "conditional", "current": True,
        "publicationAllowed": False,
        "acceptance": "pending-current-standard-fresh-compiler-exhaustive-audit-and-independent-evidence-review",
        "proofSourceCommit": REF, "baseMain": proposal["base_main"],
        "contractReview": {
            "path": REVIEW, "blob": REVIEW_BLOB,
            "sha256": sha((root / REVIEW).read_bytes()),
            "result": "source-only reviewed; executed audit and complete emitted-contract/evidence acceptance pending"
        },
        "conditionalOn": proposed["conditionalOn"],
        "originalActionHistory": HISTORY,
        "originalActionSha256": action_digest(original),
        "originalStatementAssumptionsAndNeedsPreserved": True,
        "allOtherActionsPreserved": True,
        "frozenStructureAndGeometryPreserved": True,
        "scope": proposed["evidence"],
        "records": records
    }
    audit["activeContracts"][ACTION] = {
        "nodeSha256": action_digest(proposed),
        "reviewBasis": [REVIEW],
        "sourceChecks": proposal["sourceChecks"],
        "publicationAllowed": False,
        "reviewStatus": "Source-reviewed pending proposal; final compiler/audit/evidence acceptance still required."
    }
    for record in records:
        name, digest = record["path"], record["sourceSha256"]
        assert name not in audit["sourceSha256"] or audit["sourceSha256"][name] == digest
        audit["sourceSha256"][name] = digest

    # Verify the exact scope before writing any active metadata in this private snapshot.
    for name, current in ((METADATA[0], milestones), (METADATA[1], catalogue)):
        old = before[name]
        assert [n for n in old["nodes"] if n["id"] != ACTION] == [
            n for n in current["nodes"] if n["id"] != ACTION]
        ignored = {"nodes"} | ({"sourceEvidence"} if name == METADATA[1] else set())
        assert {k: v for k, v in old.items() if k not in ignored} == {
            k: v for k, v in current.items() if k not in ignored}
    assert {k: v for k, v in catalogue["sourceEvidence"].items() if k != PACKET} == before[METADATA[1]]["sourceEvidence"]
    assert {k: v for k, v in audit["activeContracts"].items() if k != ACTION} == {
        k: v for k, v in before[METADATA[2]]["activeContracts"].items() if k != ACTION}
    for name, digest in before[METADATA[2]]["sourceSha256"].items():
        assert audit["sourceSha256"][name] == digest
    assert {k: v for k, v in audit.items() if k not in {"activeContracts", "sourceSha256"}} == {
        k: v for k, v in before[METADATA[2]].items() if k not in {"activeContracts", "sourceSha256"}}
    after_counts = dict(Counter(n["status"] for n in milestones["nodes"]))
    assert after_counts == {"proved": 610, "open": 127, "conditional": 11}
    out.mkdir(parents=True)
    (out / "INCOMPLETE").write_text("Pending blueprint preflight in progress; no proof acceptance.\n")
    for name, data in zip(METADATA, (milestones, catalogue, audit)):
        (root / name).write_bytes(dump(data))
    (root / HISTORY).parent.mkdir(parents=True, exist_ok=True)
    (root / HISTORY).write_bytes(history_bytes)

    # Deliberately use the existing ordinary builder without freeze/relayout or edits.
    command = [sys.executable, "blueprint/build.py"]
    result = subprocess.run(command, cwd=root, capture_output=True)
    (out / "builder.log").write_bytes(result.stdout + result.stderr)
    assert result.returncode == 0, "Original builder failed; inspect complete builder.log"
    changed = {}
    allowed = set(METADATA) | set(GENERATED)
    for name, record in inventory.items():
        data = (root / name).read_bytes()
        digest = sha(data)
        if digest != record["sha256"]:
            assert name in allowed, "Unexpected input changed: " + name
            changed[name] = {"beforeSha256": record["sha256"],
                "afterSha256": digest, "afterGitBlob": git_blob(data), "bytes": len(data)}
    changed[HISTORY] = {"beforeSha256": None, "afterSha256": sha(history_bytes),
        "afterGitBlob": git_blob(history_bytes), "bytes": len(history_bytes)}
    for name in set(METADATA) | {HISTORY} | set(GENERATED):
        destination = out / "files" / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(root / name, destination)
    metadata_diff = ""
    for name in METADATA:
        metadata_diff += "".join(difflib.unified_diff(
            before_bytes[name].decode().splitlines(keepends=True),
            (root / name).read_text().splitlines(keepends=True),
            fromfile="a/" + name, tofile="b/" + name))
    metadata_diff += "".join(difflib.unified_diff(
        [], history_bytes.decode().splitlines(keepends=True),
        fromfile="/dev/null", tofile="b/" + HISTORY))
    (out / "metadata.diff").write_text(metadata_diff)
    (out / "proposal.json").write_bytes(proposal_bytes)
    with gzip.GzipFile(filename=str(out / "input-inventory.json.gz"),
                       mode="wb", mtime=0) as stream:
        stream.write(args.inventory.read_bytes())
    receipt = {
        "schema": "homotopy-composition-preglue-pending-blueprint-preflight/v1",
        "sourceCommit": REF, "proposalBlob": git_blob(proposal_bytes),
        "action": ACTION, "publicationAllowed": False,
        "acceptance": "render/source-preservation preflight only; no Lean/audit/mathematical acceptance",
        "inputFiles": len(inventory),
        "inputBytes": sum(r["bytes"] for r in inventory.values()),
        "command": command, "exitCode": result.returncode,
        "builderLogSha256": sha((out / "builder.log").read_bytes()),
        "builderGitBlob": git_blob((root / "blueprint/build.py").read_bytes()),
        "beforeCounts": proposal["before_counts"], "afterCounts": after_counts,
        "changedFiles": changed,
        "preserved": [
            "all other active/candidate nodes and sourceEvidence packets",
            "all original statement/assumption/prerequisite fields",
            "all existing source-audit fingerprints and other contract reviews",
            "all hydrated Lean, manuscript, builder and template source bytes",
            "all frozen structure, layout, area and lock bytes"
        ],
        "remainingAcceptance": [
            "successful final common-controller fresh checks including exhaustive Audit",
            "independent complete emitted-type/body/axiom and evidence review",
            "replace pending acceptance text/receipts and rerun the unchanged builder",
            "root approval/publication; preserve any newer peer metadata when rebasing"
        ]
    }
    (out / "receipt.json").write_bytes(dump(receipt))
    (out / "README.txt").write_text(
        "UNPUBLISHED PENDING BLUEPRINT PROPOSAL\n\n"
        "The normal existing builder passed on pinned source 63059797 after only the "
        "reviewed target/sourceEvidence/source-review proposal. No Lean compilation or "
        "proof acceptance is claimed by this render. Do not copy the pending status "
        "into a publication branch until the complete final acceptance steps in "
        "receipt.json are satisfied.\n")
    assert sum(p.stat().st_size for p in out.rglob("*") if p.is_file()) < 32 * 1024 * 1024
    (out / "INCOMPLETE").unlink()
    print(json.dumps({key: receipt[key] for key in (
        "sourceCommit", "publicationAllowed", "inputFiles", "inputBytes",
        "beforeCounts", "afterCounts", "exitCode", "changedFiles")}))
    print(result.stdout.decode(), end="")

if __name__ == "__main__":
    main()
