#!/usr/bin/env python3
"""Integrate only the two ordinary coherent consumer records after acceptance.

This does not run Lean or grant acceptance. A separate reviewer supplies the
accepted manifest and durable evidence. Dry-run is the default. --apply invokes
the checkout's actual blueprint/build.py and never changes frozen structure.
"""

from __future__ import annotations

import argparse
import copy
import datetime
import hashlib
import json
from pathlib import Path
import re
import runpy
import subprocess
import sys


HERE = Path(__file__).resolve().parent
CONT = "gluing-smoothness--stage-coherent-native-continuity"
INDEX = "local-index-gluing--stage-coherent-recovered-index-two"
TARGETS = (CONT, INDEX)
KEY = "nativeOrdinaryCoherentContinuityIndex"
PREFIX = "JainFirst/Pairwise/"
CONT_FILES = tuple(PREFIX + "NativeOrdinaryCoherentContinuity" + suffix + ".lean"
                   for suffix in ("Tube", "Values", "", "Family", "Application", "Audit"))
INDEX_FILES = tuple(PREFIX + "NativeOrdinaryCoherentIndex" + suffix + ".lean"
                    for suffix in ("Class", "", "Carrier", "Projection", "Packet", "Application", "Audit"))
OWN_FILES = CONT_FILES + INDEX_FILES
META_FILES = ("blueprint/milestones.json", "blueprint/atomic/catalogue.json",
              "blueprint/evidence/complete-source-audit.json")
FROZEN_FILES = tuple("blueprint/" + name for name in
                     ("frozen.json", "frozen.lock.json", "frozen_layout.json", "layout_areas.json"))
AUDIT_SUMMARY = {"origins": 11, "public_heads": 49, "theorems": 43, "definitions": 6}
STD3 = {"propext", "Classical.choice", "Quot.sound"}
MUTABLE = {"status", "files", "evidence"}
GENERATED = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
CONT_NAMESPACE = "JainFirst.Unconditional.StageCoherentCorrections.StageCoherentCorrectionFamily."
INDEX_NAMESPACE = "JainFirst.Pairwise.NativeOrdinaryCoherentIndex."


def require(condition, message):
    if not condition:
        raise ValueError(message)


def digest(raw):
    return hashlib.sha256(raw).hexdigest()


def checked_path(repo, name):
    path = (repo / name).resolve()
    require(path.is_relative_to(repo) and path.is_file(), f"Missing or external file: {name}")
    return path


def git(repo, *args):
    return subprocess.check_output(["git", "-C", str(repo), *args], text=True).strip()


def nodes_by_id(document):
    result = {row["id"]: row for row in document["nodes"]}
    require(len(result) == len(document["nodes"]), "Duplicate node IDs")
    return result


def protected(row):
    return {key: value for key, value in row.items() if key not in MUTABLE | GENERATED}


def load_acceptance(repo, name):
    path = checked_path(repo, name)
    relative = path.relative_to(repo).as_posix()
    require(relative.startswith("blueprint/evidence/"), "Acceptance must be durable repository evidence")
    manifest_raw = path.read_bytes()
    manifest = json.loads(manifest_raw)
    require(manifest.get("schema") == "native-ordinary-coherent-metadata-acceptance/v1", "Wrong manifest schema")
    require(manifest.get("accepted") is True, "No accepted proof run; refusing metadata changes")
    require(re.fullmatch(r"[0-9a-f]{40}", str(manifest.get("proof_commit"))), "Missing exact accepted proof commit")
    run_id = manifest.get("run_id")
    require(type(run_id) is int and run_id > 0, "Missing accepted run ID")
    require(manifest.get("run_url") ==
            f"https://github.com/gexahedron/unit-vector-flows-lean/actions/runs/{run_id}", "Wrong run URL")
    require(manifest.get("strict_roots") == 13, "Acceptance must cover all 13 strict roots")
    require(manifest.get("audit_summary") == AUDIT_SUMMARY, "Wrong exact public-head/origin inventory")
    require(set(manifest.get("axioms", [])) == STD3, "Acceptance must cover recursive standard-three axiom checks")
    sources = manifest.get("source_sha256", {})
    require(set(sources) == set(OWN_FILES), "Acceptance must pin exactly the 13 owned source/audit roots")
    evidence = manifest.get("evidence_files", {})
    require({"compiler", "axiom_audit", "statement_review"} <= evidence.keys(), "Missing durable acceptance evidence roles")
    pinned = {relative: digest(manifest_raw), **sources}
    for role, record in evidence.items():
        source = record["path"]
        require(isinstance(source, str) and source.startswith("blueprint/evidence/"), f"External evidence for {role}")
        require(source not in META_FILES and source != relative, "Evidence hashes cannot be self-referential")
        if source in pinned:
            require(pinned[source] == record["sha256"], f"Conflicting evidence digest: {source}")
        pinned[source] = record["sha256"]
    verify_pins(repo, pinned)
    return manifest, {"path": relative, "sha256": digest(manifest_raw)}, pinned


def verify_pins(repo, pinned):
    for name, expected in pinned.items():
        require(re.fullmatch(r"[0-9a-f]{64}", str(expected)), f"Invalid SHA256: {name}")
        require(digest(checked_path(repo, name).read_bytes()) == expected, f"Accepted bytes changed: {name}")


def source_check(repo, suffix, declaration, hypotheses):
    path = PREFIX + suffix + ".lean"
    short_name = declaration.rsplit(".", 1)[-1]
    lines = checked_path(repo, path).read_text().splitlines()
    matches = [i for i, line in enumerate(lines, 1)
               if re.match(r"^\s*theorem\s+" + re.escape(short_name) + r"(?=\s|:|\(|\{|$)", line)]
    require(len(matches) == 1, f"Expected one actual public theorem declaration: {declaration}")
    return {"path": path, "declaration": declaration, "line": matches[0],
            "materialHypotheses": hypotheses, "role": "statement"}


def owned_checks(repo):
    ordinary = ("Same ordinary stage family P, positive StageWeight hw, supplied published "
                "StageCoherentCorrectionFamily K for the original threshold and physical phase slices; "
                "the complete broken-pair carrier, including the base stage, and original retained gauge.")
    packet = ("Same P and hw; OriginalLocalPacket and AllStripsRegular; "
              "the original retained base product choices Q. "
              "No additional relative-index, class-addition, coordinate-continuity or regularity premise.")
    return {
        CONT: [source_check(repo, "NativeOrdinaryCoherentContinuityApplication", CONT_NAMESPACE + name,
                            ordinary + " " + detail)
               for name, detail in (
                   ("continuous_nativeStrip_map", "The literal native maps are continuous on the original closed ray into maps of the full compactified square."),
                   ("continuous_nativeStrip_map_on_ray", "Every later closed ray restricts this same K; no new family or gauge is chosen."),
                   ("continuous_nativeStrip_map_on_open_ray", "Every later open ray restricts these same literal maps."))],
        INDEX: [
            source_check(repo, "NativeOrdinaryCoherentIndexProjection", INDEX_NAMESPACE + "localBaseStrip_polygonClass_add",
                         "Original full base-strip polygon-class addition; the fixed vertex projection preserves both labelled boundaries and every stationary factor."),
            source_check(repo, "NativeOrdinaryCoherentIndexPacket", INDEX_NAMESPACE + "exists_packetFullDerivativeIndexTwoNeck",
                         packet + " Any supplied general correction family; one common later neck on the complete carrier; actual proper-stage and realized base derivative indices."),
            source_check(repo, "NativeOrdinaryCoherentIndexApplication", INDEX_NAMESPACE + "exists_coherentFullDerivativeIndexTwoNeck",
                         packet + " The supplied actual producer K.toGeneral is retained literally at every later neck."),
            source_check(repo, "NativeOrdinaryCoherentIndexApplication", INDEX_NAMESPACE + "exists_coherentFamily_with_continuity_and_fullDerivativeIndexTwo",
                         packet + " BaseModelWeightCap and δ < cap, plus the supplied original source threshold and physical phase slices. One K is selected once using the published nonempty_stageCoherentCorrectionFamily constructor; this same K has initial-ray full-square map continuity and one later common index-two neck.")],
    }


def evidence_text(action, manifest, accepted_reference, blocked):
    if action == CONT:
        result = ("The actual published StageCoherentCorrectionFamily has continuous literal native maps "
                  "on its original closed neck ray into continuous maps of the full compactified square, "
                  "with the compact-open topology. continuous_nativeStrip_map in "
                  "NativeOrdinaryCoherentContinuityApplication.lean applies the original retained-gauge "
                  "coordinate continuity of K to the geometric recovery theorem; the closed- and open-ray "
                  "corollaries restrict this same K. The complete carrier includes the base stage. "
                  "No physical-map continuity premise, new gauge, or new family is introduced. ")
    else:
        result = ("exists_coherentFullDerivativeIndexTwoNeck in NativeOrdinaryCoherentIndexApplication.lean "
                  "gives one common later neck for the literal supplied K.toGeneral over the complete carrier. "
                  "It computes the actual selected-section derivative index at proper stages and the actual "
                  "retained realized product-section derivative index at the base, at the same original weight. "
                  "NativeOrdinaryCoherentIndexPacket.lean derives the needed special-case class-addition "
                  "index identity from the existing packet, projecting original graph class addition to each "
                  "literal vertex factor and deriving stationary-factor index zero. There is no new "
                  "hRelative, weight cap, class-conservation, index-law or regularity premise beyond the "
                  "original completed-correction inputs. The joint theorem "
                  "exists_coherentFamily_with_continuity_and_fullDerivativeIndexTwo selects one K with the "
                  "published constructor and proves both consumers for that same K. ")
    result += (f"Strict run {manifest['run_id']} at proof commit {manifest['proof_commit']} was accepted "
               f"in {accepted_reference['path']}: 13 roots, 11 implementation origins, 49 required public "
               "heads (43 theorems and 6 definitions), with exact origins/kinds and exhaustive recursive "
               "standard-three axiom checks, including private/generated declarations. "
               f"Run: {manifest['run_url']}. ")
    if blocked:
        result += ("The action remains Open because these recorded prerequisite actions are unfinished: "
                   + ", ".join(f"{row['id']} ({row['status']})" for row in blocked) + ". ")
    else:
        result += "Every recorded prerequisite is proved in the integration checkout. "
    return result + "The original statement, assumptions, full prerequisite list and frozen diagram are retained."


def preserve_unowned(before, after, kind):
    def unowned(value):
        value = copy.deepcopy(value)
        if kind in ("milestones", "catalogue"):
            for row in value["nodes"]:
                if row["id"] in TARGETS:
                    for field in MUTABLE:
                        row.pop(field, None)
            if kind == "catalogue":
                value.get("sourceEvidence", {}).pop(KEY, None)
        else:
            value.pop(KEY, None)
            for action in TARGETS:
                value["activeContracts"].pop(action, None)
            for source in OWN_FILES:
                value["sourceSha256"].pop(source, None)
        return value
    require(unowned(before) == unowned(after), f"Attempted mutation outside owned metadata: {kind}")


def main():
    require(sys.flags.optimize == 0, "Run without Python optimization; build.py validators use assertions")
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--repo", required=True, type=Path)
    parser.add_argument("--expected-head", required=True, help="Exact current integration commit")
    parser.add_argument("--base-main", required=True, help="Exact fresh upstream main already merged into HEAD")
    parser.add_argument("--acceptance", required=True, help="Repository evidence manifest, supplied only after acceptance")
    parser.add_argument("--apply", action="store_true", help="Write the three metadata files and run actual build.py")
    args = parser.parse_args()
    repo = args.repo.resolve()
    for value in (args.expected_head, args.base_main):
        require(re.fullmatch(r"[0-9a-f]{40}", value), "Use full immutable Git commit IDs")
    require(git(repo, "rev-parse", "HEAD") == args.expected_head, "Integration HEAD changed")
    subprocess.run(["git", "-C", str(repo), "merge-base", "--is-ancestor", args.base_main,
                    args.expected_head], check=True)
    protected_paths = META_FILES + FROZEN_FILES + ("blueprint/build.py",)
    require(not git(repo, "diff", "--name-only", "HEAD", "--", *protected_paths),
            "Commit/review existing metadata changes first; prerequisite closure must already be recorded")
    manifest, accepted_reference, pinned = load_acceptance(repo, args.acceptance)
    before_bytes = {name: checked_path(repo, name).read_bytes() for name in META_FILES}
    frozen = {name: digest(checked_path(repo, name).read_bytes()) for name in FROZEN_FILES}
    builder_sha256 = digest(checked_path(repo, "blueprint/build.py").read_bytes())
    original = [json.loads(before_bytes[name]) for name in META_FILES]
    milestones, catalogue, receipt = copy.deepcopy(original)
    require(milestones["meta"].get("sourceAudit") == "evidence/complete-source-audit.json",
            "Source-audit location changed; manual review required")
    live, candidates = nodes_by_id(milestones), nodes_by_id(catalogue)
    baseline = json.loads((HERE / "baseline-contracts.json").read_text())
    contracts = {row["id"]: row for row in baseline["contracts"]}
    for action in TARGETS:
        require(live[action] == candidates[action], f"Catalogue/milestone divergence: {action}")
        require(protected(live[action]) == contracts[action], f"Contract drift since reviewed main: {action}")
    checks = owned_checks(repo)
    build_api = runpy.run_path(str(checked_path(repo, "blueprint/build.py")), run_name="metadata_digest_probe")
    decisions = {}
    for action in TARGETS:
        row = live[action]
        blocked = [{"id": need, "status": live[need]["status"]}
                   for need in row["needs"] if live[need]["status"] != "proved"]
        row["status"] = "open" if blocked else "proved"
        for source in CONT_FILES if action == CONT else INDEX_FILES:
            if source not in row["files"]:
                row["files"].append(source)
        row["evidence"] = evidence_text(action, manifest, accepted_reference, blocked)
        candidates[action].update(copy.deepcopy(row))
        review = receipt["activeContracts"][action]
        if KEY not in review["reviewBasis"]:
            review["reviewBasis"].append(KEY)
        replacements = {(check["path"], check["declaration"]): check for check in checks[action]}
        retained = []
        for old in review["sourceChecks"]:
            retained.append(replacements.pop((old["path"], old["declaration"]), old))
        review["sourceChecks"] = retained + list(replacements.values())
        review["nodeSha256"] = build_api["reviewed_action_digest"](row)
        require(protected(row) == contracts[action], f"Protected contract changed: {action}")
        decisions[action] = {"status": row["status"], "unfinishedPrerequisites": blocked}
    packet = {
        "current": True, "actions": list(TARGETS), "reviewedContractMain": baseline["reviewed_main"],
        "integrationBaseMain": args.base_main, "integrationHead": args.expected_head,
        "proofCommit": manifest["proof_commit"], "runId": manifest["run_id"], "runUrl": manifest["run_url"],
        "acceptance": accepted_reference, "durableEvidence": manifest["evidence_files"],
        "strictRoots": 13, "auditSummary": AUDIT_SUMMARY, "axioms": sorted(STD3),
        "auditModules": ["JainFirst.Pairwise.NativeOrdinaryCoherentContinuityAudit",
                         "JainFirst.Pairwise.NativeOrdinaryCoherentIndexAudit"],
        "actionDecisions": decisions, "statementsAssumptionsDependenciesAndPositionsUnchanged": True,
        "records": [{"path": source, "sourceSha256": manifest["source_sha256"][source],
                     "activeSupport": [CONT if source in CONT_FILES else INDEX]} for source in OWN_FILES],
    }
    catalogue.setdefault("sourceEvidence", {})[KEY] = copy.deepcopy(packet)
    receipt[KEY] = copy.deepcopy(packet)
    receipt["sourceSha256"].update(manifest["source_sha256"])
    for before, after, kind in zip(original, (milestones, catalogue, receipt), ("milestones", "catalogue", "receipt")):
        preserve_unowned(before, after, kind)
    build_api["validate_action_inputs"](copy.deepcopy(milestones))
    print(json.dumps({"dryRun": not args.apply, "head": args.expected_head, "baseMain": args.base_main,
                      "changes": decisions, "metadataFiles": list(META_FILES), "ownedSourceCount": len(OWN_FILES)}, indent=2))
    if not args.apply:
        return
    require(git(repo, "rev-parse", "HEAD") == args.expected_head, "HEAD changed during preparation")
    for name, raw in before_bytes.items():
        require(checked_path(repo, name).read_bytes() == raw, f"Concurrent metadata edit: {name}")
    require(all(digest(checked_path(repo, name).read_bytes()) == value for name, value in frozen.items()),
            "Concurrent frozen-diagram edit")
    require(digest(checked_path(repo, "blueprint/build.py").read_bytes()) == builder_sha256,
            "Concurrent blueprint builder edit")
    verify_pins(repo, pinned)
    timestamp = datetime.datetime.now(datetime.timezone.utc).strftime("%Y%m%dT%H%M%S%fZ")
    backup = HERE / ("backup-" + timestamp + "-" + args.expected_head[:12])
    backup.mkdir()
    for name, raw in before_bytes.items():
        destination = backup / name
        destination.parent.mkdir(parents=True, exist_ok=True)
        destination.write_bytes(raw)
    print(f"Pre-write metadata backup: {backup}", flush=True)
    for name, document in zip(META_FILES, (milestones, catalogue, receipt)):
        (repo / name).write_text(json.dumps(document, ensure_ascii=False, indent=2) + "\n")
    subprocess.run([sys.executable, str(repo / "blueprint/build.py")], cwd=repo, check=True)
    verify_pins(repo, pinned)
    require(all(digest(checked_path(repo, name).read_bytes()) == value for name, value in frozen.items()),
            "Frozen diagram bytes changed; stop and inspect before publication")
    require(digest(checked_path(repo, "blueprint/build.py").read_bytes()) == builder_sha256,
            "Blueprint builder changed during integration")
    print("Actual build.py passed; all four frozen files and all accepted proof/evidence bytes are unchanged.")


if __name__ == "__main__":
    try:
        main()
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as error:
        print(f"STOP: {error}", file=sys.stderr)
        sys.exit(1)
