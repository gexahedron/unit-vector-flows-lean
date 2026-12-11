#!/usr/bin/env python3
"""Prepare the accepted D032 target-only Conditional publication.

Replay from the exact Open-status evidence baseline. This changes only the two
target records, their additive source-review receipt and one owned acceptance
file. Run the unchanged ordinary blueprint builder and preservation checker
afterward. It does not run Lean, publish a ref, or accept another action.
"""
from __future__ import annotations

from collections import Counter
import copy
import hashlib
import importlib.util
import json
from pathlib import Path
import re
import subprocess
import sys

BASELINE = "50c24c40ff53e54f04e15dab9b662c443c7c693a"
ACTION = "ordinary-low-dimensional-compactification--boundary-interior-charts"
SELECTION = "ordinary-low-dimensional-compactification--trine-compactness-selection"
DOCS = "docs/validation/native-interior-charts-d032/"
EVIDENCE = "blueprint/evidence/native-interior-charts-d032/"
PACKET = EVIDENCE + "scoped-success-48373133683-1/"
PREFIX = "JainFirst/Unconditional/NativeInteriorCharts/"
RECORD = "nativeInteriorChartsD032"


def digest(raw: bytes) -> str:
    return hashlib.sha256(raw).hexdigest()


def write_json(path: Path, value: object) -> None:
    path.write_text(json.dumps(value, ensure_ascii=False, indent=2) + "\n")


def main() -> None:
    repo = Path(sys.argv[1] if len(sys.argv) == 2 else ".").resolve()
    head = subprocess.check_output(["git", "rev-parse", "HEAD"], cwd=repo).decode().strip()
    if head != BASELINE:
        raise ValueError("Replay requires the exact reviewed Open-status baseline")
    acceptance_name = DOCS + "actual-original-contract-acceptance-d032.json"
    acceptance_bytes = (repo / acceptance_name).read_bytes()
    if digest(acceptance_bytes) != "b1d1c1c9ef2ed7669c7fdd54016cd9e31ef9186df2893b8a279614bd9d5b4cb7":
        raise ValueError("Actual independent original-contract acceptance changed")
    acceptance = json.loads(acceptance_bytes)
    if not acceptance["mathematical_action_acceptance"]:
        raise ValueError("Actual mathematical acceptance is still pending")
    recommendation = acceptance["publication_recommendation"]
    if (recommendation["status"] != "conditional"
            or recommendation["unfinished_direct_prerequisites"] != [SELECTION]):
        raise ValueError("Independent publication recommendation changed")

    reviews = copy.deepcopy(acceptance["accepted_evidence_records"])
    for name, expected in {
        acceptance_name: "b1d1c1c9ef2ed7669c7fdd54016cd9e31ef9186df2893b8a279614bd9d5b4cb7",
        DOCS + "actual-original-contract-acceptance-d032.md":
            "3650a055ffde577502cada9122a8a8b5450b591125fc4034cc24b9bb3c8d43c0",
        DOCS + "pr151-selected-packet-interface-review-d032.md":
            "f2d56525e12ba1bbb90b0eb17189862026101f7722eb480eb95005a194fa6400",
        DOCS + "disc-norm-applicability-d032.md":
            "669102543a1c5d882f021d52d7bd0b8434a747b76f04c5c635b68b6a42114b30",
        DOCS + "base-chain-disc-norm-applicability-d032.md":
            "829776a979257ccf89af01db740dd24d8d8a292bc6fc9d0be6fecd67b96b46d8",
    }.items():
        raw = (repo / name).read_bytes()
        if digest(raw) != expected:
            raise ValueError("Accepted review changed: " + name)
        reviews[name] = {"bytes": len(raw), "sha256": expected}
    for name, expected in reviews.items():
        raw = (repo / name).read_bytes()
        if len(raw) != expected["bytes"] or digest(raw) != expected["sha256"]:
            raise ValueError("Actual accepted evidence changed: " + name)

    milestones_name = "blueprint/milestones.json"
    catalogue_name = "blueprint/atomic/catalogue.json"
    receipt_name = "blueprint/evidence/complete-source-audit.json"
    milestones = json.loads((repo / milestones_name).read_bytes())
    catalogue = json.loads((repo / catalogue_name).read_bytes())
    receipt = json.loads((repo / receipt_name).read_bytes())
    before = {n["id"]: n for n in milestones["nodes"]}
    original = copy.deepcopy(before[ACTION])
    if (original["status"] != "open" or RECORD in receipt
            or digest(json.dumps(original, sort_keys=True, separators=(",", ":"),
                                 ensure_ascii=False).encode()) !=
            "ed53744e2f6d5df3749ebd57b5ee3efc2c55b46d7af2da9810156478ec20df7b"):
        raise ValueError("Original Open action or additive publication boundary changed")
    contract = acceptance["original_contract"]
    if any(original[k] != contract[k] for k in ("id", "statement", "assumptions", "needs")):
        raise ValueError("Original contract differs from actual acceptance")
    if [key for key in original["needs"] if before[key]["status"] != "proved"] != [SELECTION]:
        raise ValueError("Original unfinished prerequisite inventory changed")
    if next(n for n in catalogue["nodes"] if n["id"] == ACTION) != original:
        raise ValueError("Original catalogue and milestones disagree")
    if receipt["statusCounts"] != dict(Counter(n["status"] for n in before.values())):
        raise ValueError("Baseline source-audit counts are stale")

    specification = json.loads((repo / "ci/lean/contributions/native-interior-charts-d032.json").read_bytes())
    modules = sorted(specification["roots"] + specification["audits"])
    if len(modules) != 19 or specification["action"] != ACTION:
        raise ValueError("Accepted implementation/audit scope changed")
    files = [m.replace(".", "/") + ".lean" for m in modules]
    node = copy.deepcopy(original)
    node["status"] = "conditional"
    node["conditionalOn"] = [{"node": SELECTION,
                              "hypothesis": recommendation["full_conditional_premise"]}]
    node["files"] = original["files"] + [p for p in files if p not in original["files"]]
    node["evidence"] = (
        "Conditional on the unchanged common initial selected packet. "
        "retainedSelectedInteriorHomeomorphisms identifies the original class-B full-index-two "
        "strata with OneDimensionalPolygons at every proper stage, the empty stage and the "
        "same local-S datum. The class fibres are open in the original quotient topology; "
        "regular zero coordinates and the phase-slice index drop give both directions of "
        "the interval-neighbourhood criterion. The proper selectedSection, supplied base "
        "product derivative and certified local-S index use the same original weight. "
        "ConsumerD032 exposes the original global class transport and both original unary "
        "quotient directions. All eighteen implementations and the exhaustive audit passed "
        "fresh warning-as-error checks in run 48373133683/1. Independent actual-output reviews "
        "accepted all 48 public types, 18 complete bodies and 252 originating declarations, "
        "including 157 private declarations, with only propext, Classical.choice and Quot.sound. "
        "The complete evidence and acceptance are recorded in "
        "blueprint/evidence/native-interior-charts-d032/acceptance.json. "
        "The separate common compactness-selection construction remains Open; all seven "
        "original prerequisite arrows, original statement and original assumptions are retained."
    )

    spec = importlib.util.spec_from_file_location("d032_unchanged_blueprint_builder", repo / "blueprint/build.py")
    builder = importlib.util.module_from_spec(spec)
    spec.loader.exec_module(builder)
    node_hash = builder.reviewed_action_digest(node)
    fingerprinted = {p: digest((repo / p).read_bytes()) for p in files}
    fingerprinted.update({p: row["sha256"] for p, row in reviews.items()})
    record = {
        "schema": "native-interior-actual-acceptance-d032/v1",
        "action": ACTION, "status": "conditional", "nodeSha256": node_hash,
        "accepted_scope": acceptance["acceptance_scope"],
        "original_statement_and_assumptions_preserved": True,
        "ordered_original_prerequisites": original["needs"],
        "conditionalOn": node["conditionalOn"],
        "proof_head": "e0c40ba3bd9495f53750c074550e77c5d20307a0",
        "checked_integration": "a00ab7760efa6ae715e366a0757c2ba2f44e5018",
        "checked_base": "53cb74c56ca869acc0db338fcf8856d998e4b278",
        "proof_run": 48373133683, "proof_attempt": 1, "artifact_id": 16327771620,
        "original_zip_bytes": 11379747,
        "original_zip_sha256": "5682c8cc91fc38fb4d98608f803addcac1b4462bfecb44eac92a42d166584040",
        "original_zip_parts_manifest": PACKET + "original-artifact.zip.parts.json",
        "hosted_evidence_report": PACKET + "evidence-review.json",
        "fresh_compiler_counts": acceptance["fresh_compiler_counts"],
        "actual_audit_counts": acceptance["actual_audit_counts"],
        "actual_project_source_closure": {"modules": 3446,
            "canonical_sha256": "bfc7fc1874c1ba470bfc135f98d4e4eec82d64e2cd9203738b61cfe905618ff0",
            "record": DOCS + "actual-source-closure-map-d032.json.gz"},
        "publication_baseline": BASELINE,
        "inherited_implementation_credit": "Seventeen unchanged released implementation modules are prior work; D032 adds six literal consumer readbacks and the actual acceptance/audit evidence.",
        "implementation_and_audit_sources": files,
        "accepted_review_files": reviews,
        "source_and_review_sha256": fingerprinted,
        "paper_mismatch": False, "paper_edit_required": False,
        "unconditional_selected_packet_construction_accepted": False,
        "compiled_closed_PR151_adapter_claimed": False,
        "jain_conjecture_completed": False,
        "limits": acceptance["limits"],
    }
    own_acceptance = repo / EVIDENCE / "acceptance.json"
    if own_acceptance.exists():
        raise ValueError("Refusing to overwrite an existing acceptance record")
    write_json(own_acceptance, record)

    checks = [
        ("LocalDimension", "localOpenModel_real_iff_finrank_eq_one", "Finite-dimensional local model and its original topology; the converse uses invariance of dimension."),
        ("ClassOpen", "exists_close_native_full_class_eq", "Compact ambient manifold M, compact boundary sets L a and L b, and the supplied SquareNeighborhoodRetracts M W (L a) (L b); the original compactified strip maps keep the same full ordered input and output chords."),
        ("ChartIndex", "localIntervalAt_zero_iff_full_index_two", "The same realized regular phase slice, onto full derivative and original sliced index drop give both interval/index directions."),
        ("BaseRank", "baseExterior_full_index_eq_retained_product", "The same OriginalLocalPacket and retained base product Q; (P.data empty).hamiltonian equals (mixedStageRoundData axes').hamiltonian; the supplied CompletedPhysicalSection for that same strip and weight has a Fredholm and surjective linearization."),
        ("ProperStratum", "properStageFullIndexTwoClassHomeomorph", "The retained P, original StageWeight and AllStripsRegular witness; the index is the literal selectedSection index."),
        ("BaseStratum", "baseStageFullIndexTwoClassHomeomorph", "The same original local packet, original positive weight, BaseModelWeightCap and bound, with the caller's exact retained product choices."),
        ("RetainedTrineStratum", "retainedTrineFullIndexTwoClassHomeomorph", "The original F/aL/full chord pair/class and OriginalLocalPacket at the same weight; the full index is certified on the actual spatial section."),
        ("Selected", "retainedSelectedInteriorHomeomorphisms", "One supplied P, hw, Qbase, hRegular, full hPacket, hCap and hdelta-cap are reused in all proper/base/local-S consumers; the common initial selection remains an explicit prerequisite."),
        ("ConsumerD032", "stripPoint_mem_stage_native_class_subspace", "The original full signed class uses mixedStagePairClassMap at every stage, including empty; companion readbacks retain both original unary quotient directions."),
    ]
    target_review = receipt["activeContracts"][ACTION]
    target_review["nodeSha256"] = node_hash
    target_review["reviewBasis"].append(RECORD)
    for module, declaration, hypotheses in checks:
        path = PREFIX + module + ".lean"
        text = (repo / path).read_text()
        match = re.search(r"(?m)^(?:theorem|def|abbrev|structure) " + re.escape(declaration) + r"\b", text)
        if match is None:
            raise ValueError("Accepted source declaration is absent: " + declaration)
        target_review["sourceChecks"].append({"path": path, "declaration": declaration,
            "line": text[:match.start()].count("\n") + 1,
            "materialHypotheses": hypotheses, "role": "proof"})
    receipt[RECORD] = record
    receipt["sourceSha256"].update(fingerprinted)
    receipt["reviewFiles"]["evidence/native-interior-charts-d032/acceptance.json"] = digest(own_acceptance.read_bytes())
    for data in (milestones, catalogue):
        data["nodes"] = [copy.deepcopy(node) if n["id"] == ACTION else n for n in data["nodes"]]
    receipt["statusCounts"] = dict(Counter(n["status"] for n in milestones["nodes"]))
    write_json(repo / milestones_name, milestones)
    write_json(repo / catalogue_name, catalogue)
    write_json(repo / receipt_name, receipt)
    print(json.dumps({"action": ACTION, "status": "conditional", "nodeSha256": node_hash,
                      "acceptance_sha256": digest(own_acceptance.read_bytes()),
                      "original_prerequisites": len(original["needs"]),
                      "new_source_checks": len(checks), "status_counts": receipt["statusCounts"]}))


if __name__ == "__main__":
    main()
