#!/usr/bin/env python3
"""Apply only the accepted cylindrical energy action to immutable reviewed main inputs."""
from pathlib import Path
from collections import Counter
import argparse, copy, hashlib, json, re, shutil

ACTION = "cylindrical-continuation-energy"
SOURCE = "a28a9a0d9208e82a3b438a48ca3500458aa3a452"
PREFIX = "docs/validation/cylindrical-continuation-energy-f3f9/"
RUN = PREFIX + "run-48502473923/"
KEY = "cylindricalContinuationEnergyF3f9"
OWNED = "JainFirst/Unconditional/CylindricalContinuationEnergy/"
NAMES = ["Core", "Endpoints", "PhysicalArea", "PhysicalAreaRelative",
         "PhysicalAreaSelected", "Bounds", "Paper", "Audit"]
PINS = {
 PREFIX + "actual-full-contract-acceptance-a28.json": "f8be2ec08b659369070a6cd13d9d60d094c4291248753263b2e300927fdb6b57",
 PREFIX + "actual-exported-contract-review-a28.json": "ffc3fda5a2038a22d594912b0846bbe161b30d76a36b444388461db5738efe92",
 RUN + "verification-report.json": "e1bb5b5eb20cebf40264e1da1076af8bc08feda415e67decc7b59f195ebe1e7a",
 RUN + "audit-review/audit-review-index.json": "52760635ebb9836b8068df928e6644fc59d54d40825f9793972c716de623e918",
 RUN + "generated-definition-review.json": "28b1020aa64f55996921ef822488b4564b86b8c1bef116b17bbea4747431e50f",
 RUN + "original-authentication.json": "6685a7e0cc7d03b17659e35347b720669b710e57b1f92c1302d055f103eb1703",
}
FILES = ["blueprint/milestones.json", "blueprint/atomic/catalogue.json",
         "blueprint/evidence/complete-source-audit.json"]
GEOMETRY = ["blueprint/frozen.json", "blueprint/frozen.lock.json",
            "blueprint/frozen_layout.json", "blueprint/layout_areas.json"]

def digest(data): return hashlib.sha256(data).hexdigest()
def identity(path):
    b = path.read_bytes()
    return {"bytes": len(b), "sha256": digest(b),
            "git_blob": hashlib.sha1(b"blob " + str(len(b)).encode() + b"\0" + b).hexdigest()}
def load(path): return json.loads(path.read_bytes())
def write(path, data):
    path.parent.mkdir(parents=True, exist_ok=True)
    path.write_text(json.dumps(data, indent=2, ensure_ascii=False) + "\n")
def node_digest(node):
    generated = {"sources", "mathReferences", "mathContext", "mathReferenceNote"}
    return digest(json.dumps({k: v for k, v in node.items() if k not in generated},
                             ensure_ascii=False, sort_keys=True).encode())

def main():
    p = argparse.ArgumentParser()
    p.add_argument("--source-repo", type=Path, required=True)
    p.add_argument("--prepared-tree", type=Path, required=True)
    p.add_argument("--output", type=Path, required=True)
    p.add_argument("--integration-pin", type=Path, required=True)
    p.add_argument("--integration-pin-sha256", required=True)
    a = p.parse_args()
    repo, tree = a.source_repo.resolve(), a.prepared_tree.resolve()
    assert not a.output.exists(), "Preserve any earlier promotion receipt"
    assert re.fullmatch(r"[0-9a-f]{64}", a.integration_pin_sha256)
    raw_pin = a.integration_pin.read_bytes()
    assert digest(raw_pin) == a.integration_pin_sha256
    pin = json.loads(raw_pin)
    assert pin["schema"] == "cylindrical-energy-reviewed-integration-pin/v1"
    assert pin["proof_source_commit"] == SOURCE
    main_commit = pin["main_commit"]
    assert re.fullmatch(r"[0-9a-f]{40}", main_commit)
    expected_counts = pin["status_counts"]
    assert set(expected_counts) == {"proved", "open", "conditional"}
    assert all(type(v) is int and v >= 0 for v in expected_counts.values())
    assert expected_counts["open"] >= 1
    expected_nodes, expected_edges = pin["active_nodes"], pin["active_edges"]
    assert type(expected_nodes) is int and expected_nodes == sum(expected_counts.values())
    assert type(expected_edges) is int and expected_edges >= 0
    after_counts = dict(expected_counts)
    after_counts["proved"] += 1
    after_counts["open"] -= 1
    assert set(pin["metadata_sha256"]) == set(FILES)
    assert set(pin["geometry_sha256"]) == set(GEOMETRY)
    for name, expected in {**pin["metadata_sha256"], **pin["geometry_sha256"]}.items():
        assert identity(tree / name)["sha256"] == expected, name
    assert identity(tree / "blueprint/build.py")["sha256"] == pin["builder_sha256"]
    integration_review = pin["integration_review"]
    review_path = integration_review["path"]
    assert review_path.startswith(PREFIX) and review_path.endswith(".json")
    assert (repo / review_path).resolve().is_relative_to(repo)
    pins = dict(PINS)
    pins[review_path] = integration_review["sha256"]
    for name, expected in pins.items():
        assert identity(repo / name)["sha256"] == expected, name
    acceptance = load(repo / (PREFIX + "actual-full-contract-acceptance-a28.json"))
    verification = load(repo / (RUN + "verification-report.json"))
    assert acceptance["status"] == "accepted-for-the-original-cylindrical-continuation-energy-action"
    assert acceptance["source_commit"] == verification["source_commit"] == SOURCE
    assert verification["status"] == "verified-scoped-compiler-and-exhaustive-audit-evidence"
    total = verification["audit"]["total"]
    assert (total["origins"], total["declarations"], total["private"], total["exported"],
            total["printed_types"], total["printed_definition_bodies"], total["required_public"]) == (7,244,209,35,244,213,17)
    assert len(verification["fresh_roots"]) == 8
    assert verification["fresh_owned_output_companions_rehashed"] == 48
    assert set(total["distinct_axioms"]) == {"propext", "Classical.choice", "Quot.sound"}

    reviewed_inputs = load(repo / review_path)
    assert reviewed_inputs["integration_main_commit"] == main_commit
    assert reviewed_inputs["accepted_proof_source_commit"] == SOURCE
    original = load(repo / (PREFIX + "original-action.json"))["action"]
    before = {name: load(tree / name) for name in FILES}
    baseline = copy.deepcopy(before)
    milestones, catalogue, audit = [before[name] for name in FILES]
    nodes = {n["id"]: n for n in milestones["nodes"]}
    candidates = {n["id"]: n for n in catalogue["nodes"]}
    assert len(nodes) == expected_nodes and sum(len(n["needs"]) for n in nodes.values()) == expected_edges
    assert dict(Counter(n["status"] for n in nodes.values())) == expected_counts
    assert nodes[ACTION] == candidates[ACTION] == original
    assert original["status"] == "open" and len(original["needs"]) == 5
    assert all(nodes[n]["status"] == "proved" for n in original["needs"])
    assert KEY not in catalogue["sourceEvidence"] and KEY not in audit
    assert audit["activeContracts"][ACTION]["nodeSha256"] == node_digest(original)
    geometry = {name: identity(tree / name) for name in GEOMETRY}
    old_contract = copy.deepcopy(audit["activeContracts"][ACTION])
    source_records = []
    for name in NAMES:
        relative = OWNED + name + ".lean"
        expected = verification["source_control_sha256"][relative]
        assert identity(repo / relative)["sha256"] == expected
        (tree / relative).parent.mkdir(parents=True, exist_ok=True)
        shutil.copyfile(repo / relative, tree / relative)
        assert identity(tree / relative)["sha256"] == expected
        assert relative not in audit["sourceSha256"]
        audit["sourceSha256"][relative] = expected
        source_records.append({"path":relative,"sourceSha256":expected,"activeSupport":[ACTION]})

    node = copy.deepcopy(original)
    node["status"] = "proved"
    node["files"] += [r["path"] for r in source_records]
    node["evidence"] = (
      "For the retained original cylindrical data on a proper edge stage, the same full-product "
      "strips and original movingEvaluation degree satisfy the stated bound. One nonnegative "
      "constant covers both selected one-way directions and both original round-trip orders, "
      "all complete ordered endpoints, all nonnegative necks, and every auxiliary parameter in "
      "each prechosen closed ball. The proof retains the same selected families, cap records, "
      "collared classes and endpoint chords and combines the original area-degree calibration "
      "with the uniform collar and analytic corrections. Fixed-index, regularity and "
      "compactification applications remain separate.")
    for collection in (milestones["nodes"], catalogue["nodes"]):
        index = next(i for i,n in enumerate(collection) if n["id"] == ACTION)
        collection[index] = copy.deepcopy(node)
    def evidence(name): return {"path":name, **identity(repo / name)}
    packet = {
      "action": ACTION, "status": "proved", "current": True, "sourcePullRequest":229,
      "proofSourceCommit":SOURCE, "integrationBaseCommit":main_commit,
      "originalActionHistory":PREFIX+"original-action.json",
      "originalPrerequisites":original["needs"], "nodeSha256":node_digest(node),
      "originalStatementAssumptionsAndNeedsPreserved":True,
      "allOtherActionsPreserved":True, "frozenStructureAndGeometryPreserved":True,
      "statusCountsBefore":expected_counts,
      "statusCountsAfter":after_counts,
      "producer":{"runId":48502473923,"runAttempt":1,"jobId":148999926128,
        "sourceCommit":SOURCE,"workflow":".github/workflows/cylindrical-continuation-energy-f3f9.yml",
        "artifactId":16383541792,"artifactName":"cylindrical-continuation-energy-f3f9-48502473923-1",
        "originalZip":RUN+"original.zip","zipBytes":8157898,
        "zipSha256":"0b11a3368b2038845c3313163f463ea58a64ba904ff823d52af72e4571699411",
        "zipGitBlob":"a88a46459d22e4d4b5021373b2c88712dc050ca9"},
      "freshOwnedRoots":8,"freshOwnedOutputCompanions":48,"implementationOrigins":7,
      "allOriginDeclarations":244,"privateDeclarations":209,"exportedDeclarations":35,
      "completeTypes":244,"definitionBodies":213,"requiredPublicHeads":17,
      "requiredPublicDeclarations":sorted(verification["audit"]["required_public_full_types"]),
      "distinctAxioms":total["distinct_axioms"],
      "verification":evidence(RUN+"verification-report.json"),
      "providerAuthentication":evidence(RUN+"original-authentication.json"),
      "originalContractReview":evidence(PREFIX+"actual-full-contract-acceptance-a28.json"),
      "exportedContractReview":evidence(PREFIX+"actual-exported-contract-review-a28.json"),
      "generatedDefinitionReview":evidence(RUN+"generated-definition-review.json"),
      "auditExtraction":evidence(RUN+"audit-review/audit-review-index.json"),
      "integrationCompatibility":evidence(review_path),
      "scope":acceptance["mathematical_contract"],
      "remainingBoundary":"Only this energy action is promoted. Regularity, fixed-index attachment, compactification, gluing and the unconditional Jain theorem retain their separate obligations.",
      "records":source_records,
    }
    catalogue["sourceEvidence"][KEY] = packet
    checks = []
    namespaces = {
       "Core":"JainFirst.Unconditional.CylindricalContinuationEnergy.",
       "Endpoints":"JainFirst.Unconditional.CylindricalContinuationEnergy.",
       "PhysicalArea":"JainFirst.Unconditional.CylindricalContinuationEnergy.",
    }
    specifications = [
      ("Core","exists_energy_bound_of_area_calibration","Generic calibration lemma; its physical area and original degree hypotheses are discharged by the actual Bounds applications. Reference chosen across the entire carrier, with the empty case handled."),
      ("Core","exists_uniform_energy_bound_of_finite_fibres","Only the complete endpoint fibre index is finite; no solution-finiteness assumption."),
      ("Endpoints","retained_moving_start_chords_finite","Original retained complete start-chord carrier, proper edge stage, and original end-family hypotheses."),
      ("Endpoints","retained_moving_finish_chords_finite","Original retained complete finish-chord carrier under the same original proper-stage hypotheses."),
      ("PhysicalArea","energy_le_of_capped_windows","Same actual strip, Floer equation, cylindrical end Hamiltonians, cap cuts and cap correction. Lower collar bound suffices; no collar-limit premise."),
      ("PhysicalAreaRelative","selectedRelativeContinuation_energy_le_actualCollaredArea_on_ball","Existing original packet weight and retained relative families; fixed complete ends and prechosen ball. One allowance before all T>=0, auxiliary parameters and actual strips."),
      ("PhysicalAreaSelected","selectedContinuation_energy_le_actualCollaredArea_on_ball","Same original selected one-way family, cap records and unflattened class, uniformly on its prescribed ball."),
      ("Bounds","selectedRelativeContinuation_uniform_energy_le_originalDegree","Original area-degree calibration and complete endpoint carriers. Full actual degree is the sum of movingEvaluation of the same actualCollaredClass."),
      ("Bounds","selectedContinuation_uniform_energy_le_originalDegree","Original one-way family and full endpoints; fixed-end reference and finite-endpoint sum give the common original-degree bound."),
      ("Paper","exists_common_cylindrical_continuation_energy_bound","Original packet weight/proper stage and both retained Family objects; C precedes direction, full endpoints, strips, all nonnegative necks and variable parameters in prechosen balls."),
      ("Paper","exists_selected_cylindrical_continuation_energy_bound","Both literal selected one-way members and both original relative orders; chooses its own enclosing one-way radius, without an extra membership premise. C may depend on fixed original context and prescribed relative radius."),
    ]
    for module,name,hypotheses in specifications:
        relative = OWNED+module+".lean"
        lines = (tree/relative).read_text().splitlines()
        locations = [i+1 for i,line in enumerate(lines) if re.match(r"^theorem\s+"+re.escape(name)+r"\b",line)]
        assert len(locations)==1,(module,name)
        checks.append({"path":relative,"declaration":namespaces.get(module,"JainFirst.Pairwise.NativeCylindricalSelectedComparison.")+name,
                       "line":locations[0],"materialHypotheses":hypotheses})
    audit["activeContracts"][ACTION] = {
       "nodeSha256":node_digest(node),"reviewBasis":old_contract["reviewBasis"]+[KEY],
       "sourceChecks":checks}
    for name,expected in pins.items(): audit["reviewFiles"]["../"+name] = expected
    audit["statusCounts"]=after_counts
    audit[KEY]={"action":ACTION,"proofSourceCommit":SOURCE,"integrationBaseCommit":main_commit,
      "statusCountsBefore":packet["statusCountsBefore"],"statusCountsAfter":packet["statusCountsAfter"],
      "originalContractReview":packet["originalContractReview"],"verification":packet["verification"],
      "originalAction":original,"previousActiveContract":old_contract,"sourceSha256":{r["path"]:r["sourceSha256"] for r in source_records},
      "scope":packet["scope"],"addedActions":[],"retiredActions":[],"arrowsAdded":[],"arrowsRemoved":[],
      "allOtherActionsPreserved":True,"frozenStructureAndGeometryPreserved":True,
      "freshWholeProjectCompilationClaimed":False}
    for old,new in zip(baseline[FILES[0]]["nodes"],milestones["nodes"]):
        assert old==new or old["id"]==ACTION
    for old,new in zip(baseline[FILES[1]]["nodes"],catalogue["nodes"]):
        assert old==new or old["id"]==ACTION
    for name,value in baseline[FILES[1]]["sourceEvidence"].items():
        assert catalogue["sourceEvidence"][name]==value
    for key,value in baseline[FILES[2]].items():
        if key not in {"activeContracts","sourceSha256","statusCounts","reviewFiles"}:
            assert audit[key]==value,key
    for key,value in baseline[FILES[2]]["activeContracts"].items():
        assert key==ACTION or audit["activeContracts"][key]==value
    for key,value in baseline[FILES[2]]["sourceSha256"].items():
        assert audit["sourceSha256"][key]==value
    for key,value in baseline[FILES[2]]["reviewFiles"].items():
        assert audit["reviewFiles"][key]==value
    backup=tree.parent/"before-energy-promotion"
    assert not backup.exists()
    for name in FILES:
        destination=backup/name;destination.parent.mkdir(parents=True,exist_ok=True)
        shutil.copyfile(tree/name,destination)
    for name,data in before.items(): write(tree/name,data)
    assert geometry=={name:identity(tree/name) for name in GEOMETRY}
    result={"schema":"cylindrical-energy-target-only-promotion-current-main/v1",
      "status":"accepted-target-only-metadata-applied-normal-build-and-independent-diff-review-pending",
      "integration_base":main_commit,"proof_source":SOURCE,"action":ACTION,
      "before":original,"after":node,"before_node_sha256":node_digest(original),"after_node_sha256":node_digest(node),
      "before_counts":packet["statusCountsBefore"],"after_counts":packet["statusCountsAfter"],
      "nodes":expected_nodes,"arrows":expected_edges,"added_actions":[],"retired_actions":[],"changed_other_actions":[],
      "integration_pin":identity(a.integration_pin),
      "preserved_geometry":geometry,"source_records":source_records,
      "metadata":{name:{"before":identity(backup/name),"after":identity(tree/name)} for name in FILES},
      "actual_acceptance":packet["originalContractReview"],"actual_verification":packet["verification"],
      "normal_build_performed_by_this_script":False}
    write(a.output,result)
    print(json.dumps({"status":result["status"],"counts":result["after_counts"],
                      "report":str(a.output),"report_identity":identity(a.output)},indent=2))
if __name__ == "__main__": main()
