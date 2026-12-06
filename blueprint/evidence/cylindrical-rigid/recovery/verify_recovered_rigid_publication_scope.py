#!/usr/bin/env python3
"""Read-only metadata/source scope check for the recovered rigid contribution.

This checks integration preservation. It does not replay Lean or substitute for
the separately reviewed recovery certificate. The baseline must be explicit.
"""
import collections
import copy
import hashlib
import json
from pathlib import Path
import re
import subprocess
import sys

ROOT = Path(__file__).resolve().parent
REPO = ROOT / "unit-vector-flows-lean"
ORIGINAL = ROOT / "build/original-final-artifacts"
ACTION = "cross-block-equation--rigid-finiteness"
EI = "cross-block-bubbles--relative-chain-energy-index"
REG = "cylindrical-test-curves--all-strip-regularity"
SPHERE = "JainFirst/Unconditional/CrossBlock/Mass/BubbleCostSphere.lean"
PACKET = "cylindricalRigidFiniteness"
CERT = "evidence/cylindrical-rigid.json"
PARSER_EVIDENCE = "blueprint/evidence/cylindrical-rigid/recovery/ImportHeaders.lean"
SOURCE_CHECKPOINT = "481df1b25d8aded0a1f9bfd00cad92abd284899d"
HISTORICAL_MAIN = "c6ebff43512cdb88be686060103a975560cfbca1"
NAMES = ["Concentration", "Profiles", "ProfilesLiteral", "Necks", "Convergence",
         "Isolation", "Finiteness", "FinitenessLiteral", "Aligned", "IsolationAudit", "Audit"]
SOURCES = ["JainFirst/Pairwise/NativeCylindricalRigid" + n + ".lean" for n in NAMES]
JSON_PATHS = ["blueprint/milestones.json", "blueprint/atomic/catalogue.json",
              "blueprint/atomic/manifest.json", "blueprint/atomic/decisions.json",
              "blueprint/evidence/complete-source-audit.json"]


def require(condition, message):
    if not condition:
        raise AssertionError(message)


def git(*args):
    return subprocess.check_output(["git", *args], cwd=REPO)


def sha(data):
    return hashlib.sha256(data).hexdigest()


def counts(nodes):
    return dict(collections.Counter(n["status"] for n in nodes))


def main():
    require(len(sys.argv) in {2, 4} and re.fullmatch(r"[0-9a-f]{40}", sys.argv[1]),
            "Pass the full explicit reviewed-main commit, optionally --recorded-main COMMIT")
    base = sys.argv[1]
    recorded_main = base
    if len(sys.argv) == 4:
        require(sys.argv[2] == "--recorded-main" and re.fullmatch(r"[0-9a-f]{40}", sys.argv[3]),
                "Only --recorded-main with a full commit is supported")
        recorded_main = sys.argv[3]
        require(subprocess.run(["git", "merge-base", "--is-ancestor", recorded_main, base],
                               cwd=REPO, check=False).returncode == 0,
                "Recorded evidence main is not an ancestor of the publication baseline")
    intervening_main_changes = git("diff", "--name-only", recorded_main, base, "--").decode().splitlines()
    require(not intervening_main_changes or intervening_main_changes == ["blueprint/coordination.md"],
            "Intervening main changes exceed the separately reviewed coordination-only reconciliation")
    head = git("rev-parse", "HEAD").decode().strip()
    require(git("rev-parse", base + "^{commit}").decode().strip() == base,
            "Baseline must identify the exact commit")
    require(subprocess.run(["git", "merge-base", "--is-ancestor", base, head],
                           cwd=REPO, check=False).returncode == 0,
            "Reviewed baseline is not an ancestor of HEAD")
    require(subprocess.run(["git", "merge-base", "--is-ancestor", SOURCE_CHECKPOINT, head],
                           cwd=REPO, check=False).returncode == 0,
            "Checked source checkpoint is not retained")
    before_bytes = {p: git("show", base + ":" + p) for p in JSON_PATHS}
    current_bytes = {p: (REPO / p).read_bytes() for p in JSON_PATHS}
    old = {p: json.loads(b) for p, b in before_bytes.items()}
    new = {p: json.loads(b) for p, b in current_bytes.items()}
    old_m = old[JSON_PATHS[0]]
    new_m = new[JSON_PATHS[0]]
    old_nodes = {n["id"]: n for n in old_m["nodes"]}
    new_nodes = {n["id"]: n for n in new_m["nodes"]}
    target_old = old_nodes[ACTION]
    target_new = new_nodes[ACTION]
    require(target_old["status"] == "open" and target_new["status"] == "conditional",
            "The sole action must change Open to Conditional")
    require({x["node"] for x in target_new["conditionalOn"]} == {EI, REG}
            and len(target_new["conditionalOn"]) == 2,
            "The two original analytic inputs must be explicit")
    require(new_nodes[EI]["status"] == "open" and new_nodes[REG]["status"] == "open",
            "Upstream status changed; reconcile the mathematical scope")
    require(all(new_nodes[k]["status"] == "proved" for k in target_old["needs"] if k not in {EI, REG}),
            "Another required input is no longer proved")
    require(target_new["files"] == list(dict.fromkeys(target_old["files"] + SOURCES)),
            "Target files differ from original files plus exactly the eleven checked roots")
    for path in JSON_PATHS[:2]:
        a = old[path]
        b = new[path]
        require([n["id"] for n in a["nodes"]] == [n["id"] for n in b["nodes"]],
                path + ": node sequence changed")
        for x, y in zip(a["nodes"], b["nodes"]):
            if x["id"] != ACTION:
                require(x == y, path + ": another node changed: " + x["id"])
            else:
                allowed = {"status", "files", "evidence", "conditionalOn"}
                require({k: v for k, v in x.items() if k not in allowed} ==
                        {k: v for k, v in y.items() if k not in allowed},
                        path + ": target mathematical contract changed")
                require(y == target_new, "Catalogue and active target records disagree")
    normalized_m = copy.deepcopy(new_m)
    normalized_m["nodes"] = copy.deepcopy(old_m["nodes"])
    require(normalized_m == old_m, "Non-node milestone metadata changed")

    source_hashes = {}
    for path in SOURCES:
        module = path[:-5].replace("/", ".")
        receipt = json.loads((ORIGINAL / "blueprint/evidence/cylindrical-rigid/strict" /
                              (module + ".json")).read_bytes())
        current = (REPO / path).read_bytes()
        source_hashes[path] = sha(current)
        require(source_hashes[path] == receipt["inputs_before"]["source:" + module],
                "Checked source changed: " + path)
        require(current == git("show", SOURCE_CHECKPOINT + ":" + path),
                "Source differs from historical strict checkpoint: " + path)
    cleanup = json.loads((ORIGINAL / "blueprint/evidence/cylindrical-rigid/upstream-import-cleanup.json").read_bytes())
    change = cleanup["change"]
    sphere_old = git("show", base + ":" + SPHERE)
    sphere_new = (REPO / SPHERE).read_bytes()
    require(sha(sphere_old) == change["beforeSourceSha256"], "Unexpected baseline Sphere source")
    require(sphere_old.count(change["removedLine"].encode()) == 1,
            "Sphere original import occurrence is ambiguous")
    require(sphere_new == sphere_old.replace(change["removedLine"].encode(), change["addedLine"].encode()),
            "Sphere changed beyond the single reviewed import replacement")
    require(sha(sphere_new) == change["afterSourceSha256"], "Sphere differs from historical strict source")

    cat = copy.deepcopy(new[JSON_PATHS[1]])
    cat["nodes"] = copy.deepcopy(old[JSON_PATHS[1]]["nodes"])
    packets = cat["sourceEvidence"]
    require(PACKET not in old[JSON_PATHS[1]]["sourceEvidence"] and PACKET in packets,
            "Unexpected own packet pre-existence or omission")
    packet = packets.pop(PACKET)
    require(packet["current"] is True and packet["evidence"] == CERT, "Own source packet has wrong scope")
    records = packet["records"]
    require([r["path"] for r in records] == SOURCES, "Own packet must list exactly the eleven sources")
    for r in records:
        require(r["sourceSha256"] == source_hashes[r["path"]], "Own packet source hash mismatch")
        require(r["activeSupport"] == ([] if r["path"].endswith("Audit.lean") else [ACTION]),
                "Own packet advertises support for another action")
    update_reason = ("Only the public SelectedBubbles import is replaced by public Native.BlockC2SphereDegree; "
                     "theorem statements and proof bodies are unchanged. Current-source verification is separate "
                     "from this packet's historical proof evidence.")
    changes = []
    for name in ("crossBlockMassSupport", "completeSourceAudit"):
        current_packet = packets[name]
        original_packet = old[JSON_PATHS[1]]["sourceEvidence"][name]
        require(current_packet.get("current") is True and original_packet.get("current") is True,
                "Only current Sphere packet records may receive the new hash")
        indices = [i for i, r in enumerate(original_packet["records"]) if r["path"] == SPHERE]
        require(len(indices) == 1, "Expected one Sphere record in " + name)
        i = indices[0]
        prior = original_packet["records"][i]
        expected = copy.deepcopy(prior)
        expected["sourceSha256"] = sha(sphere_new)
        expected["sourceUpdate"] = {"previousSourceSha256": prior["sourceSha256"],
                                    "verification": CERT, "reason": update_reason}
        require(current_packet["records"][i] == expected, "Unreviewed Sphere packet fields changed")
        current_packet["records"][i] = copy.deepcopy(prior)
        changes.append({"packet": name, "index": i})
    require(cat == old[JSON_PATHS[1]], "Unrelated catalogue metadata or historical packets changed")

    decisions = copy.deepcopy(new[JSON_PATHS[3]])
    require(isinstance(decisions["nodes"][ACTION]["reason"], str), "Missing target decision reason")
    decisions["nodes"][ACTION]["reason"] = old[JSON_PATHS[3]]["nodes"][ACTION]["reason"]
    require(decisions == old[JSON_PATHS[3]], "Another decision or target decision field changed")

    manifest = copy.deepcopy(new[JSON_PATHS[2]])
    require(PACKET not in old[JSON_PATHS[2]], "Own manifest packet unexpectedly existed")
    integration = manifest.pop(PACKET)
    require(integration["actions"] == [ACTION] and integration["statusChanges"] == {ACTION: "open -> conditional"},
            "Integration advertises another action or status")
    require(integration["addedActions"] == [] and integration["retiredActions"] == [] and
            integration["arrowsAdded"] == 0 and integration["arrowsRemoved"] == 0,
            "Integration adds/removes actions or arrows")
    require(integration["reconciledMain"] == recorded_main and integration["historicalSourceCheckpoint"] == SOURCE_CHECKPOINT
            and integration["historicalReviewedMain"] == HISTORICAL_MAIN, "Wrong evidence baselines")
    require(integration["sourceSha256"] == source_hashes, "Wrong integration source set")
    require(integration["newLocalKernelVerificationDuringRecovery"] is False
            and integration["historicalStrictRoots"] == 15, "Historical/fresh compiler scope mislabeled")
    require(integration["historicalOriginAudit"] == {"origins": 9, "declarations": 191,
            "privateGenerated": 137, "requiredPublicHeads": 28, "theorems": 27, "definitions": 1},
            "Wrong historical audit totals")
    require(integration["statusCountsBefore"] == counts(old_m["nodes"]) and
            integration["statusCountsAfter"] == counts(new_m["nodes"]), "Wrong dynamic status counts")
    active_ids = set(new_nodes)
    outside = [n for n in new[JSON_PATHS[1]]["nodes"] if n["id"] not in active_ids]
    out_counts = counts(outside)
    count_refresh = {"activeActions": len(new_m["nodes"]),
                     "dependencyArrows": sum(len(n["needs"]) for n in new_m["nodes"]),
                     "cataloguedActions": len(new[JSON_PATHS[1]]["nodes"]),
                     "preservedOutsideActive": len(outside),
                     "preservedProvedActions": out_counts.get("proved", 0),
                     "preservedOpenActions": out_counts.get("open", 0),
                     "preservedConditionalActions": out_counts.get("conditional", 0)}
    expected_counts = {**old[JSON_PATHS[2]]["counts"], **count_refresh}
    require(manifest["counts"] == expected_counts, "Manifest counts do not match actual unchanged records")
    require(integration["manifestCountRefresh"]["before"] == old[JSON_PATHS[2]]["counts"] and
            integration["manifestCountRefresh"]["after"] == expected_counts, "Count refresh provenance mismatch")
    manifest["counts"] = copy.deepcopy(old[JSON_PATHS[2]]["counts"])
    require(manifest == old[JSON_PATHS[2]], "Unrelated manifest metadata changed")

    audit = copy.deepcopy(new[JSON_PATHS[4]])
    require(PACKET not in old[JSON_PATHS[4]] and audit.pop(PACKET) == integration,
            "Source audit integration packet is missing or differs")
    require(audit["statusCounts"] == counts(new_m["nodes"]), "Wrong current source-audit counts")
    audit["statusCounts"] = copy.deepcopy(old[JSON_PATHS[4]]["statusCounts"])
    expected_hashes = {**old[JSON_PATHS[4]]["sourceSha256"], **source_hashes, SPHERE: sha(sphere_new)}
    require(audit["sourceSha256"] == expected_hashes, "Unrelated source-audit hashes changed")
    audit["sourceSha256"] = copy.deepcopy(old[JSON_PATHS[4]]["sourceSha256"])
    contract = audit["activeContracts"][ACTION]
    prior = old[JSON_PATHS[4]]["activeContracts"][ACTION]
    expected_hash = sha(json.dumps(target_new, ensure_ascii=False, sort_keys=True).encode())
    require(contract["nodeSha256"] == expected_hash, "Target active-contract digest mismatch")
    require(contract["reviewBasis"] == prior["reviewBasis"] + [CERT, "evidence/cylindrical-rigid-referee.md",
            "evidence/cylindrical-rigid-recovery.md"], "Unrelated review basis changed")
    require(contract["sourceChecks"][:len(prior["sourceChecks"])] == prior["sourceChecks"],
            "Historical target source checks changed")
    additions = contract["sourceChecks"][len(prior["sourceChecks"]):]
    require(len(additions) == 10, "Expected exactly ten new target source checks")
    for entry in additions:
        require(entry["path"] in SOURCES and entry["declaration"] in
                (REPO / entry["path"]).read_text().splitlines()[entry["line"] - 1],
                "New source check does not bind its current declaration")
    for key in ("nodeSha256", "reviewBasis", "sourceChecks"):
        contract[key] = copy.deepcopy(prior[key])
    require(audit == old[JSON_PATHS[4]], "Unrelated source audit or another active contract changed")

    diff = git("diff", "--name-status", base, "--").decode().splitlines()
    changed = {}
    for line in diff:
        columns = line.split("\t")
        require(len(columns) == 2 and columns[0] in {"A", "M"}, "Unexpected deletion/rename/type change")
        changed[columns[1]] = columns[0]
    lean_changes = {p: s for p, s in changed.items() if p.endswith(".lean") and p != PARSER_EVIDENCE}
    require(lean_changes == {**{p: "A" for p in SOURCES}, SPHERE: "M"},
            "Lean changes exceed eleven additive roots and the Sphere replacement")
    others = git("ls-files", "--others", "--exclude-standard", "-z").decode().split("\0")
    changed_paths = set(changed) | {p for p in others if p}
    fixed_allowed = set(SOURCES) | {SPHERE, *JSON_PATHS, "README.md", "blueprint/README.md", "leftover_plan.md",
        "blueprint/index.html", "blueprint/dependency_graph.svg", "blueprint/atomic/history/cylindrical-rigid-before.json",
        "blueprint/evidence/cylindrical-rigid.json", "blueprint/evidence/cylindrical-rigid.md",
        "blueprint/evidence/cylindrical-rigid-referee.md", "blueprint/evidence/cylindrical-rigid-recovery.md"}
    unexpected_paths = sorted(p for p in changed_paths if p not in fixed_allowed
                              and not p.startswith("blueprint/evidence/cylindrical-rigid/"))
    require(not unexpected_paths,
            "A path outside the owned integration scope changed: " + repr(unexpected_paths))
    require(not any(p.endswith(".lean") and p != PARSER_EVIDENCE for p in others if p),
            "Untracked Lean source is outside the checked roots")
    require(sha((REPO / PARSER_EVIDENCE).read_bytes()) ==
            "62e50db628039902bc12288dcf16522b2c2071bfcb4a25b705298458fc4a2eee",
            "Evidence-only source-header parser changed")
    for path in ["AGENTS.md", "blueprint/coordination.md", "JainFirst/Pairwise/NativeBaseStageQuotientFredholm.lean"]:
        require((REPO / path).read_bytes() == git("show", base + ":" + path), "Protected parallel work changed: " + path)
    history_path = "blueprint/atomic/history/cylindrical-rigid-before.json"
    require((REPO / history_path).read_bytes() == (ORIGINAL / history_path).read_bytes(),
            "Historical target snapshot rewritten")
    for path, historical_name in [
        ("blueprint/evidence/cylindrical-rigid-referee.md", "historical-referee.md"),
        ("blueprint/evidence/cylindrical-rigid.md", "historical-report.md"),
    ]:
        original = (ORIGINAL / path).read_text()
        archived = REPO / "blueprint/evidence/cylindrical-rigid/recovery" / historical_name
        require(archived.read_bytes() == (ORIGINAL / path).read_bytes(),
                "Exact historical report copy changed: " + historical_name)
        notice = ("> **Publication recovery notice.** The mathematical argument and review below are preserved "
            "from the pre-outage verification. Its machine-evidence paragraphs refer to the original certificate "
            "with SHA-256 `9bde2a5d176f5f6bdca40160efe799814bdb836d602a7dcced780be30a6d1349`, whose bytes and full "
            "compiled-artifact manifest were lost. The [current recovery certificate](cylindrical-rigid.json) is a "
            "new record: it binds preserved historical strict receipts and fresh source/configuration/pin checks, "
            "and claims no new proof compilation or recovery of the missing compiled outputs. Read the "
            "[recovery boundary](cylindrical-rigid-recovery.md) and [independent recovery review]"
            "(cylindrical-rigid/recovery/referee.md). The [unmodified original report]"
            "(cylindrical-rigid/recovery/" + historical_name + ") remains preserved byte-for-byte.")
        title, separator, body = original.partition("\n\n")
        require(separator and (REPO / path).read_text() == title + separator + notice + "\n\n" + body,
                "Primary report differs beyond the exact historical-evidence notice: " + path)
    require(git("rev-parse", "HEAD").decode().strip() == head, "HEAD changed during review")
    require(all((REPO / p).read_bytes() == b for p, b in current_bytes.items()),
            "Integrated JSON changed during review")
    print(json.dumps({"scopeAccepted": True, "reviewedMain": base, "recordedEvidenceMain": recorded_main,
        "interveningMainChanges": intervening_main_changes, "sourceBranchHead": head,
        "scope": "Independent source and metadata preservation check; no Lean replay or compiled-artifact acceptance.",
        "activeActions": len(new_m["nodes"]), "activeArrows": count_refresh["dependencyArrows"],
        "activeStatusCountsBefore": counts(old_m["nodes"]), "activeStatusCountsAfter": counts(new_m["nodes"]),
        "cataloguedActions": len(new[JSON_PATHS[1]]["nodes"]),
        "catalogueStatusCountsBefore": counts(old[JSON_PATHS[1]]["nodes"]),
        "catalogueStatusCountsAfter": counts(new[JSON_PATHS[1]]["nodes"]),
        "onlyChangedAction": ACTION, "conditionalOn": [EI, REG], "newProofAndAuditLeanSources": 11,
        "evidenceOnlySourceHeaderParser": PARSER_EVIDENCE,
        "existingLeanChanges": [{"path": SPHERE, "operation": "one-line public import replacement"}],
        "currentSphereRecords": changes, "otherNodesContractsPacketsHistoryAndParallelSourcesPreserved": True,
        "frozenGeometryTemplatesManuscriptAndAGENTSPreserved": True,
        "allowedGeneratedOutputs": ["blueprint/index.html", "blueprint/dependency_graph.svg"],
        "historicalEvidenceBytesPreserved": True,
        "certificateAcceptance": "Separate recovery referee/certificate review required."}, indent=2))


if __name__ == "__main__":
    main()
