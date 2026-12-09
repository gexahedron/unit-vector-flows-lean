#!/usr/bin/env python3
"""Apply one accepted action update without changing mathematical contracts."""
import argparse
import collections
import copy
import hashlib
import json
from pathlib import Path
import subprocess

ACTION = "collar-coverage--disc-slice-boundary-traces"
KEY = "discFaceBoundaryTraces23e8"
SOURCE = "54d61f40f1bb05375df4cad20f41299e205a89e0"


def sha(raw):
    return hashlib.sha256(raw).hexdigest()


def read(path):
    return json.loads(path.read_bytes())


def write(path, value):
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")


def digest(node):
    return sha(json.dumps(node, ensure_ascii=False, sort_keys=True).encode())


def main():
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument("--repo", required=True, type=Path)
    p.add_argument("--proposal", required=True, type=Path)
    a = p.parse_args()
    root = a.repo
    evidence = root / "blueprint/evidence/disc-face-boundary-traces-23e8"
    acceptance = read(evidence / "acceptance.json")
    assert acceptance["decision"] == "ACCEPTED"
    assert acceptance["source_commit"] == SOURCE
    subprocess.run(["git", "merge-base", "--is-ancestor", SOURCE, "HEAD"],
                   cwd=root, check=True)
    publication_base = subprocess.check_output(["git", "rev-parse", "HEAD"],
                                               cwd=root, text=True).strip()
    plan = read(a.proposal / "metadata-plan.json")
    original = read(a.proposal / "original-action.json")
    proposed = read(a.proposal / "proposed-after-action.json")
    assert original["id"] == proposed["id"] == ACTION
    assert proposed["status"] == "proved" and original["status"] == "open"
    assert digest(proposed) == plan["afterNodeSha256"]
    protected = set(original) - {"status", "files", "evidence"}
    assert set(proposed) == set(original)
    assert all(proposed[k] == original[k] for k in protected)
    for path, want in plan["newSourceSha256Entries"].items():
        assert sha((root / path).read_bytes()) == want, path
    frozen_paths = ["blueprint/" + name for name in
                    ("frozen.json", "frozen.lock.json", "frozen_layout.json",
                     "layout_areas.json", "archived.html", "bundled.html")]
    frozen = {name: sha((root / name).read_bytes()) for name in frozen_paths}
    before_nodes = {}
    changed = []
    for name in ("blueprint/milestones.json", "blueprint/atomic/catalogue.json"):
        path = root / name
        data = read(path)
        before_nodes[name] = copy.deepcopy(data["nodes"])
        found = [i for i, n in enumerate(data["nodes"]) if n["id"] == ACTION]
        assert len(found) == 1 and data["nodes"][found[0]] == original
        data["nodes"][found[0]] = proposed
        assert all(x == y for x, y in zip(before_nodes[name], data["nodes"])
                   if x["id"] != ACTION)
        write(path, data)
        changed.append(name)
    milestones = read(root / "blueprint/milestones.json")
    counts = dict(collections.Counter(n["status"] for n in milestones["nodes"]))
    edges = sum(len(n["needs"]) for n in milestones["nodes"])
    assert len(milestones["nodes"]) == len(before_nodes["blueprint/milestones.json"])
    assert edges == sum(len(n["needs"]) for n in before_nodes["blueprint/milestones.json"])
    audit_path = root / "blueprint/evidence/complete-source-audit.json"
    audit = read(audit_path)
    assert audit["activeContracts"][ACTION]["nodeSha256"] == digest(original)
    assert KEY not in audit
    audit["activeContracts"][ACTION] = plan["sourceAuditContract"]
    audit[KEY] = {
        "date": "2026-12-08", "actions": [ACTION], "sourceCommit": SOURCE,
        "acceptance": "evidence/disc-face-boundary-traces-23e8/acceptance.json",
        "mathematicalReview": "evidence/disc-face-boundary-traces-23e8/source-review.json",
        "freshRoots": 7, "origins": 6, "declarations": 55,
        "privateDeclarations": 26, "requiredPublicHeads": 14,
        "recursiveAxioms": ["propext", "Classical.choice", "Quot.sound"],
        "originalStatementAssumptionsAndNeedsPreserved": True,
        "manuscriptChangeRequired": False,
    }
    audit["sourceSha256"].update(plan["newSourceSha256Entries"])
    audit["statusCounts"] = counts
    write(audit_path, audit)
    changed.append("blueprint/evidence/complete-source-audit.json")
    manifest_path = root / "blueprint/atomic/manifest.json"
    manifest = read(manifest_path)
    assert KEY not in manifest
    entry = copy.deepcopy(plan["atomicManifestEntry"])
    entry.update(sourceCommit=SOURCE, runId=48137890333, runAttempt=1,
                 jobId=147731239068)
    manifest[KEY] = entry
    write(manifest_path, manifest)
    changed.append("blueprint/atomic/manifest.json")
    coordination_path = root / "blueprint/coordination.md"
    coordination = coordination_path.read_text()
    paragraphs = coordination.split("\n\n")
    indexes = [i for i, text in enumerate(paragraphs)
               if text.startswith("Active Codex exact disc-face reverse-trace lane")]
    assert len(indexes) == 1 and ACTION in paragraphs[indexes[0]]
    old_claim = paragraphs[indexes[0]]
    paragraphs[indexes[0]] = (
        "Completed Codex exact disc-face reverse-trace lane (8 Dec, session `23e8c899da47`): "
        "RELEASED exactly `collar-coverage--disc-slice-boundary-traces`. "
        "One positive radius works for the SAME supplied original W and retained uniform-frame packet, "
        "before every ordinary stage (including the empty stage), complete ordinary/local-S face carrier, "
        "node, positive scale, boundary side and longitudinal coordinate. The literal original tube "
        "has exact forward-and-converse trace membership; nearby original brane points have trace-plane "
        "coordinates unique in the original full tube radius, so every already supplied inverse reader "
        "has the same trace membership. Seven fresh strict roots, exhaustive six-origin/55-declaration/"
        "26-private/14-public-head Std3 audit, independent original-contract review, full-checkpoint "
        "verification and local actual-output verification passed. Source `54d61f4`, "
        "[proof PR #118](https://github.com/gexahedron/unit-vector-flows-lean/pull/118), "
        "[acceptance](evidence/disc-face-boundary-traces-23e8/acceptance.json). "
        "Original statement, assumptions, needs and selected witnesses are unchanged; no manuscript "
        "change is required. Only this action is promoted. Scale transport, preglue closeness, "
        "commutators, inverse, corrections, collars, continuation and the separate building-root repair "
        "retain their existing ownership and obligations."
    )
    coordination_path.write_text("\n\n".join(paragraphs))
    changed.append("blueprint/coordination.md")
    build = subprocess.run(["python3", "blueprint/build.py"], cwd=root, text=True,
                           stdout=subprocess.PIPE, stderr=subprocess.STDOUT)
    (evidence / "blueprint-build.log").write_text(build.stdout)
    assert build.returncode == 0, build.stdout
    assert frozen == {name: sha((root / name).read_bytes()) for name in frozen_paths}
    for name, old_nodes in before_nodes.items():
        actual = read(root / name)["nodes"]
        assert len(actual) == len(old_nodes)
        assert [x for x in actual if x["id"] != ACTION] == [x for x in old_nodes if x["id"] != ACTION]
    preservation = {
        "schema": "disc-trace-blueprint-preservation-23e8/v1",
        "decision": "ONE_ORIGINAL_ACTION_PROMOTED_WITH_FROZEN_LAYOUT",
        "publication_base_commit": publication_base, "source_commit": SOURCE,
        "action": ACTION, "changed_node_fields": ["status", "files", "evidence"],
        "original_node_sha256": digest(original), "accepted_node_sha256": digest(proposed),
        "all_other_node_records_unchanged": True, "protected_node_fields_unchanged": sorted(protected),
        "action_count": len(milestones["nodes"]), "dependency_edges": edges,
        "status_counts": counts, "frozen_files_sha256": frozen,
        "build_command": ["python3", "blueprint/build.py"], "build_exit_code": build.returncode,
        "changed_metadata_files": changed,
        "previous_claim_sha256": sha(old_claim.encode()),
    }
    write(evidence / "preservation.json", preservation)
    print(json.dumps({"decision": preservation["decision"], "counts": counts,
                      "nodes": len(milestones["nodes"]), "edges": edges}))


if __name__ == "__main__":
    main()
