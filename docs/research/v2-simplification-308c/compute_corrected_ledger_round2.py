#!/usr/bin/env python3
"""Compute an unapplied v2 route and ledger without editing the active graph."""

import collections
import copy
import hashlib
import json
from pathlib import Path

ROOT = Path(__file__).resolve().parents[3]
OUT = Path(__file__).resolve().parent
PROPOSAL = OUT / "blueprint-migration.json"
CURRENT = ROOT / "blueprint/milestones.json"
MAIN_COMMIT = "14389c1bebb71335e2ad8bbecb51409c475c9fc8"
ORIGINAL_PROPOSAL_SHA = "6d88678a356076487018284ae6e3c74be3c66969ea27496ba5c5e696d90cfe90"


def sha(path):
    return hashlib.sha256(path.read_bytes()).hexdigest()


def counts(nodes):
    return {"nodes": len(nodes), "edges": sum(len(n["needs"]) for n in nodes),
            "statuses": dict(collections.Counter(n["status"] for n in nodes))}


def closure(nodes, root="target"):
    done, visiting = set(), set()

    def visit(name):
        assert name in nodes, ("missing prerequisite", name)
        assert name not in visiting, ("dependency cycle", name)
        if name in done:
            return
        visiting.add(name)
        for dep in nodes[name]["needs"]:
            visit(dep)
        visiting.remove(name)
        done.add(name)

    visit(root)
    return [nodes[x] for x in sorted(done)]


def main():
    assert sha(PROPOSAL) == ORIGINAL_PROPOSAL_SHA
    old = json.loads(PROPOSAL.read_text())
    original = json.loads(CURRENT.read_text())["nodes"]
    before = {n["id"]: n for n in original}
    assert counts(original) == {"nodes": 791, "edges": 2340,
                                "statuses": {"proved": 608, "open": 172, "conditional": 11}}
    nodes = copy.deepcopy(before)
    for update in old["nodeUpdates"]:
        # A newly accepted peer result keeps its complete current statement,
        # prerequisites, files and evidence, even where an old Open scope was narrowed.
        if before[update["id"]]["status"] == "open":
            nodes[update["id"]] = copy.deepcopy(update["after"])
    for node in old["newNodes"]:
        nodes[node["id"]] = copy.deepcopy(node)
    first_on_current = counts(closure(nodes))
    coefficient_detour = [
        "weights--rational-values", "weights--rational-characteristic-two",
        "weights--rational-conservation", "weights--rational-cubic-sum",
        "vertex-coefficients--universal-domain", "vertex-coefficients--universal-involution",
        "vertex-coefficients--specialization", "vertex-coefficients--fraction-field-adapter",
        "vertex-count--finite-coefficient-descent",
    ]
    removed_new = coefficient_detour + ["transverse-test-image--compact-retract-data",
                                      "semilinear-vertex-cancellation--one-diagonal"]
    compact_inputs = nodes["transverse-test-image--compact-retract-data"]["needs"]
    for node in nodes.values():
        expanded = []
        for dep in node["needs"]:
            if dep == "transverse-test-image--compact-retract-data":
                expanded.extend(compact_inputs)
            elif dep == "semilinear-vertex-cancellation--one-diagonal":
                expanded.append("semilinear-vertex-cancellation--scalar-pair")
            elif dep == "final-route--rational-retracted":
                expanded.append("final-route--retracted")
            else:
                expanded.append(dep)
        node["needs"] = list(dict.fromkeys(expanded))
    for name in removed_new:
        del nodes[name]
    endpoint = nodes.pop("final-route--rational-retracted")
    endpoint.update(
        id="final-route--retracted",
        title="Deduce the graph theorem from the reduced generic witness",
        statement="The same generic-circulation finite native stage-count witness, with the actual retracted edge comparisons and no all-stage square field, implies Jain's first conjecture.",
        needs=["reduction", "intersection", "weights", "stage-induction--retracted"],
        files=["JainFirst/Pairwise/RetractedFiniteStageCountEndpoint.lean",
               "JainFirst/Pairwise/RawGenericFiniteEndpoint.lean"],
        evidence="Existing additive source jainFirstConjecture_of_retractedGenericFiniteCountWitnesses; exact source/audit/original-contract acceptance is separate. No rational coefficient field or specialization is required.")
    nodes[endpoint["id"]] = endpoint
    nodes["joint--base-zero"] = copy.deepcopy(before["joint--base-zero"])
    nodes["vertex-model"]["statement"] = before["vertex-model"]["statement"]
    nodes["vertex-model"]["needs"] = [
        "vertex-zero--one-diagonal-native" if dep == "vertex-zero" else dep
        for dep in before["vertex-model"]["needs"]]
    nodes["vertex-model"]["files"] = ["JainFirst/Pairwise/NativeHeightOneDiagonal.lean",
                                      "JainFirst/Pairwise/NativeHeightFiniteVertex.lean"]
    nodes["vertex-model"]["assumptions"] = "Keep the one originally selected S, full native carriers, original integer exponents and the original generic-circulation field. Use the same inverse incident units and their already constructed compatible local field automorphism. Retain the original endpoint-gauge comparison. The only weakened matrix premise is the scalar (x₀,x₀) diagonal identity for x₀=(false,false); no coefficient extension, descent or specialization is required."
    nodes["vertex-model"]["evidence"] = "The same generic-field native matrix is the conclusion. One local diagonal boundary identity remains required; the additive native implication does not construct that geometric identity."
    nodes["pair-square--local-height-curvature"]["statement"] = "For the same selected S and its original native matrix over the original generic coefficient field, the (x₀,x₀) entry of the square equals the sum of its two actual frozen-boundary Maslov-two disc potentials, where x₀ is the fixed native (false,false) chord."
    nodes["pair-square--local-height-zero"]["statement"] = "For the same local datum S and the compatible inverse incident generic-circulation units, the (x₀,x₀) entry of its original finite matrix squared is zero, where x₀ is the fixed native (false,false) chord."
    nodes["pair-square--local-height-zero"]["needs"] = copy.deepcopy(before["pair-square--local-height-zero"]["needs"])
    nodes["pair-square--local-height-zero"]["assumptions"] = old["scopeDefinitions"]["localDiagonal"].replace("M+", "x₀") + "Use the same inverse incident generic-circulation units in the original matrix and both actual boundary potentials. Their existing characteristic-two and cubic-sum identities cancel this single entry over the original field."
    nodes["joint--edge-comparison"]["assumptions"] = "S,T are exactly the same coherent P stage matrices and original generic-circulation coefficients. U,W,O are the selected original native Q counts, not arbitrary convenient matrices. Retractions are U←S, O←S, C←O and T←W in the direction of the primitive inclusion; no strictification of C onto P is required."
    nodes["target"]["files"] = ["JainFirst/Graph.lean",
                                 "JainFirst/Pairwise/RetractedFiniteStageCountEndpoint.lean",
                                 "JainFirst/Pairwise/RawGenericFiniteEndpoint.lean"]
    native = nodes["vertex-zero--one-diagonal-native"]
    native["needs"] = [dep for dep in native["needs"] if dep not in removed_new]
    native["statement"] = "For the same selected native height datum, complete finite isolated fibres, native parity and compatible automorphism of the original coefficient field, the single native (x₀,x₀) diagonal identity implies that the complete original Bool×Bool matrix and every original finite coefficient sum vanish, with x₀=(false,false)."
    native["files"] = ["JainFirst/Pairwise/NativeHeightOneDiagonal.lean"]
    native["evidence"] = "Additive source candidate in PR175, commit ae6f8e832e3da98ed303e1b5f614bc92126a03e5. The native support and both symmetry comparisons are derived on the original carriers; no Fin4 shaped-matrix adapter or coefficient specialization is used. Local fresh compiler attempt ended247 with no diagnostic/output; hosted validation and actual audit-output review remain pending."
    reversal = nodes["vertex-zero--cross-fibre-reversal"]
    reversal["statement"] = "For the same complete finite native height fibres over the original field, antipodal reversal carries the weighted sum from x to y to the weighted sum from ρy to ρx, multiplied by one actual endpoint unit."
    reversal["files"] = ["JainFirst/Pairwise/NativeHeightOneDiagonal.lean"]
    reversal["evidence"] = "Source candidate from the existing whole-fibre reversal homeomorphism, actual signed labelled-class formula and endpoint-constant native coefficient ratio. Compiler/audit acceptance is pending; no new regularity, index or gauge is assumed."
    nodes["local-diagonal--stationary-node-normalization"]["files"] = [
        "JainFirst/Pairwise/NativeStationaryDiscNodeNormalization.lean"]
    nodes["local-diagonal--stationary-node-normalization"]["statement"] = "For the same stationary minimal-disc face at x₀, move its root attachment to the reference flag at strip length zero in the existing rooted FullBuilding quotient, retaining the identical FaceRep, disc component, boundary label and identity vertex permutation. Separately, longitudinal translation normalizes the actual compact-square preglue and preserves the native translation-quotient point of every genuine nonstationary strip, its original labelled polygon class and native coefficient."
    nodes["local-diagonal--stationary-node-normalization"]["assumptions"] = "Use the original two-component stationary face and its existing DiscFaceInputs and marked-disc representative. The stationary root is a component of the rooted building; it is not asserted to be a point of the nonstationary native StripModuli carrier. Preserve the insertion scale, root and disc representative. No rerooting of an arbitrary building, extraction theorem, gluing theorem or weighted-norm invariance is assumed or concluded."
    nodes["local-diagonal--stationary-node-normalization"]["evidence"] = "Separate additive source candidate in PR177, commit 5615d6149bb1f6f5fc926b5993195b289508a226. Compiler and original-contract acceptance remain pending. This does not prove a uniform inverse estimate in any weighted norm."
    nodes["transverse-test-image--compact-autonomous-weights"]["files"] = [
        "JainFirst/Pairwise/CompactAutonomousWeightIdentity.lean"]
    nodes["transverse-test-image--compact-autonomous-weights"]["evidence"] = "Separate additive source candidate in PR176, commit c99fab0c7ac2a21653b6554b9134e0090fd8e96f, for the original compact autonomous weights. Fresh compilation, exhaustive audit and exact scope acceptance remain pending; no identity-face regularity or counted homotopy is inferred."
    old_prefix = ("Required cases are the original moving-cylinder round trip and the three compact based round trips retained by transverse-test-image--compact-retract-data. In a compact case A denotes its actual based compact endpoint, K1,K2 its already selected ordered compact comparisons, the lower track is constant, and H_tau,c is the actual compactRoundTrip/selectedCompactRelativeData family. The original formulas below apply to these literal objects, complete endpoint paths, original characters and same retained norms; no moving-only theorem is credited for this added case. The original moving case and all its specified data are preserved verbatim as that case. ")
    compact_scope = copy.deepcopy(old["scopeDefinitions"]["compactRoundTrips"])
    compact_scope.update(
        compact_sphere_incoming="Based endpoint A=U, intermediate endpoint B=S; the two actual selected compact comparison members have the exact collars for this ordered endpoint pair and its reverse. This supplies ChainRetract U S.",
        compact_sphere_outgoing="Based endpoint A=O after the prescribed exact Hamiltonian boundary transport, intermediate endpoint B=S; both actual outgoing compact comparison families and their retained selected members must be attached at these literal endpoints. This supplies ChainRetract O S. This true-end case is not supplied merely by ordinaryToSelectedIncoming.",
        compact_torus_incoming="Based endpoint A=T, intermediate endpoint B=W; the two actual selected compact comparison members have the exact collars for this ordered endpoint pair and its reverse. This supplies ChainRetract T W.",
        common_retention="S and T are the original P stage matrices, U,W,O the original selected Q/native matrices. For each compact pair (A,B)=(U,S),(O,S),(T,W), construct or attach actual CompactContinuationFamily Qf:A,B and Qr:B,A and retain their exact selected members K1=Qf.family.data bf and K2=Qr.family.data br. At the true outgoing end, the original upper boundary is the actual trace image of the stage brane: the distinct Open compact-outgoing-family-attachment action must construct the exact time gauge taking both boundaries to one fixed pair, prove full chord/class/coefficient/operator transport and supply both actual comparison families with one compatible regular selection. Existing compactRoundTrip and selectedCompactRelativeData construct the interpolation only after these objects are supplied. H_0,c is the literal ofStripData A; its middle datum is B, and the large-neck windows contain the identical selected K1,K2. The relative-regularity action selects c* once in the original joint finite collection and every consumer retains it, the full endpoint paths, original weight, characters, tubes and frames.",
        compact_confinement="The compact cases have fixed boundary supports in their actual compact graph target and constant lower track. Use sphereProductInclusion of that target as the ambient embedding, and their actual compact energy, class and index formulas. The moving case keeps its existing planar-window theorem and cylindrical ambient embedding.",
        middle_datum="In the original moving case A′ is A viewed over the other test curve. In compact cases A′=B: S for the U- or O-based trips, and W for the T-based trip. No compact middle datum is identified with its based endpoint A.",
        identity_face="The identity solution is the stationary strip u(s,t)=x(t) along the full Hamiltonian chord of A. It need not be point-constant when the compact endpoint Hamiltonian is nonzero. Its original autonomous labelled class and endpoint normalization determine weight one; retain the exact compact identity-class/weight attachment.",
        direct_inputs=compact_inputs,
        proof_boundary="All broadened analytic actions remain Open. The 73 homotopy actions are accompanied by continuation-analysis--parameter-data, continuation-analysis--identity-face-regularity, cylindrical-comparison--actual-index-attachment, and the new compact outgoing-family, endpoint-regularity and counted-retract actions. Their compact family attachment, native inverses, corrections and coverage are real remaining work. A moving-only theorem does not prove the compact case.")
    new_prefix = ("Required cases are the original moving-cylinder round trip and compact based pairs (A,B)=(U,S),(O,S),(T,W), with the exact scope dictionary in scope_definitions.compact_round_trips. In a compact case the middle datum A′ is B, the lower track is constant, the ambient embedding is sphereProductInclusion of the actual compact target, and the identity strip is u(s,t)=x(t) along the complete chord. Retain the actual selected fixed-boundary Qf,Qr members and use compactRoundTrip/selectedCompactRelativeData only after their endpoint attachment and selection are established; the outgoing true-end case has its own explicit Open compact-outgoing-family-attachment action. The six former data inputs are retained directly: " + ", ".join(compact_inputs) + ". The following cylindrical-member, other-test-curve and moving-track descriptions specify the original moving case; in compact cases substitute the literal A,B,Qf,Qr and fixed boundaries just defined. No moving-only theorem is credited for the added compact case. ")
    for node in nodes.values():
        if node["id"] not in before or before[node["id"]]["status"] == "open":
            if old_prefix in node.get("assumptions", ""):
                node["assumptions"] = node["assumptions"].replace(old_prefix, new_prefix)
    endpoint_reg = nodes["transverse-test-image--compact-endpoint-regularity"]
    endpoint_reg["statement"] = "At both literal compact endpoints of each pair (A,B)=(U,S),(O,S),(T,W), the actual autonomous state operator is onto at the retained continuation weight, for nonstationary and stationary strips, with the original endpoint index convention. Use the actual outgoing fixed-pair gauge and selected families supplied by the separate compact-outgoing-family-attachment action."
    endpoint_reg["assumptions"] = compact_scope["common_retention"] + " " + compact_scope["compact_confinement"]
    endpoint_reg["evidence"] = "Open actual compact endpoint operator/weight attachment. The independent outgoing family construction and selection are counted as a separate Open prerequisite, not silently included in an interpolation constructor. Original P proper/base and Q end regularity can be reused only after identifying the same operators and retained weight, or proving their actual kernel/cokernel comparison. Neither a new endpoint nor a smaller weight may be selected downstream."
    retract = nodes["transverse-test-image--independent-weighted-retract"]
    retract["assumptions"] = compact_scope["common_retention"] + " " + compact_scope["identity_face"]
    retract["evidence"] = "Open counted compact application. Its distinct compact-outgoing-family-attachment prerequisite explicitly retains construction/attachment and joint regular selection of the outgoing comparison families. This action uses those identical members, original finite counts, weights and completed homotopy boundary identification. Two intertwiners or an interpolation constructor supplied with Qf,Qr do not prove this action."
    outgoing_id = "transverse-test-image--compact-outgoing-family-attachment"
    nodes[outgoing_id] = {
        "id": outgoing_id, "title": "Attach the actual outgoing compact comparison families",
        "statement": "For the same selected true outgoing end Q(p*) and ordinary inserted-stage datum P, construct the exact time-dependent Hamiltonian gauge that takes both actual boundary labels to one fixed pair. Identify its complete chord paths, original integral classes and coefficient evaluation, and original weighted state operators. Construct the two resulting admissible compact comparison families and obtain one compatible regular selection retained by every later compact round-trip consumer.",
        "status": "open", "needs": ["continuation-data", "continuation-regularity", "continuation-analysis--common-weight", "cylindrical-test-curves--compact-end-branes", "cylindrical-test-curves--end-frame-transport", "transverse-test-image--zero-h-final-frame", "end-blocks"],
        "files": ["JainFirst/Pairwise/NativeRelativeContinuationCompactSelected.lean", "JainFirst/Pairwise/NativeRelativeContinuationCompactRelative.lean", "JainFirst/Pairwise/NativeSelectedContinuationRegularityPaper.lean"],
        "assumptions": "Retain the original selected graph-stage and cylindrical end packets, height, full chord paths, positive weight, reference characters and endpoint normalization. The outgoing upper boundary is nativeTraceEdgeEndHomeomorph applied to edgeStage(insert e s); no preservation of vertexConstraint by that final map is assumed. The time gauge must identify both boundaries, its actual equations and the same original-weight operators. Its coefficient transport must match the original O count used by the retract, with every required endpoint unit explicit. Selection uses the same finite/countable collection and the retained admissible families; it may not replace the ordinary or cylindrical selections. No new square-zero or homotopy-count hypothesis is part of this producer.",
        "evidence": "Open independent native attachment. General compact interpolation, exact final-frame transport and selection theorems are reusable ingredients. selectedCompactRelativeData only consumes supplied same-fixed-pair Qf,Qr; PaperContinuation.ordinaryToSelectedIncoming covers the false incoming end, while selectedCompact covers fixed end indices. Neither alone constructs the required ordinary↔true-outgoing physical pair with both-boundary transport and the original weighted selection. This missing construction is separately counted and has no implementation candidate in this packet.",
        "legacyId": "transverse-test-image", "group": "Replacing one edge", "paper": "s31", "paperLabel": "§3.1"}
    for consumer in ["continuation-analysis--parameter-data", "cylindrical-comparison--actual-index-attachment", "transverse-test-image--compact-endpoint-regularity", "transverse-test-image--independent-weighted-retract"]:
        nodes[consumer]["needs"].append(outgoing_id)
    nodes["continuation-homotopies--parameter-small-energy"]["statement"] = nodes["continuation-homotopies--parameter-small-energy"]["statement"].replace("ι the fixed ambient embedding of the cylindrical comparison ambient", "ι the fixed cylindrical ambient embedding in the moving case and sphereProductInclusion of the actual compact target in each compact case")
    identity = nodes["continuation-homotopies--identity-face-count"]
    identity["assumptions"] = identity["assumptions"].replace("its value one comes from the zero class of a constant strip", "its value one comes from the identity class of the stationary strip along the full chord, with the original endpoint normalization; this does not assert a point-constant map for a nonzero compact Hamiltonian")
    for name, node in nodes.items():
        if name not in before or before[name]["status"] == "open":
            for key in ("statement", "assumptions", "evidence"):
                if isinstance(node.get(key), str):
                    node[key] = node[key].replace("M+", "x₀").replace("M₊", "x₀")
    active = closure(nodes)
    ids = {n["id"] for n in active}
    removed = [copy.deepcopy(n) for n in original if n["id"] not in ids]
    new = [copy.deepcopy(n) for n in active if n["id"] not in before]
    changed = [n for n in active if n["id"] in before and n != before[n["id"]]]
    retained_nonopen = [n for n in active if n["id"] in before and before[n["id"]]["status"] != "open"]
    assert all(n == before[n["id"]] for n in retained_nonopen)
    assert all(n["status"] == "open" for n in new)
    assert len(new) == 11 and len(removed) == 23 and len(retained_nonopen) == 599
    assert counts(active) == {"nodes": 779, "edges": 2291,
                              "statuses": {"proved": 589, "open": 180, "conditional": 10}}
    source_candidates = {
        "triangular-algebra--raw-primitives": {"source": "JainFirst/Pairwise/RawStripExactness.lean", "validation": "Earlier six-root fresh compilation exists; exact current-source/origin/audit acceptance is separate."},
        "triangular-algebra--retracted-comparison": {"source": "JainFirst/Pairwise/RetractedEdgeComparison.lean", "validation": "Earlier six-root fresh compilation exists; exact current-source/origin/audit acceptance is separate."},
        "stage-induction--retracted": {"source": "JainFirst/Pairwise/RetractedFiniteStageCountEndpoint.lean", "validation": "Earlier six-root fresh compilation exists; exact current-source/origin/audit acceptance is separate."},
        "final-route--retracted": {"source": "JainFirst/Pairwise/RetractedFiniteStageCountEndpoint.lean", "validation": "Existing generic endpoint, no new wrapper. Earlier six-root fresh compilation exists; exact acceptance is separate."},
        "local-diagonal--stationary-node-normalization": {"source": "JainFirst/Pairwise/NativeStationaryDiscNodeNormalization.lean", "validation": "Source candidate; fresh verification pending."},
        "transverse-test-image--compact-autonomous-weights": {"source": "JainFirst/Pairwise/CompactAutonomousWeightIdentity.lean", "validation": "Source candidate; fresh verification and exact action-scope review pending."},
        "vertex-zero--cross-fibre-reversal": {"source": "JainFirst/Pairwise/NativeHeightOneDiagonal.lean", "validation": "Source reviewed; local exit247 with empty log, hosted PR175 pending."},
        "vertex-zero--one-diagonal-native": {"source": "JainFirst/Pairwise/NativeHeightOneDiagonal.lean", "validation": "Source reviewed; local exit247 with empty log, hosted PR175 pending."},
    }
    for row in source_candidates.values():
        row["source_sha256_at_ledger"] = sha(ROOT / row["source"])
        row["accepted_status_applied"] = False
    missing_implementation = sorted({n["id"] for n in new} - set(source_candidates))
    narrowed = [x for x in old["scopeNarrowedOpenNodes"] if x in ids and before[x]["status"] == "open"]
    broadened = old["explicitlyBroadenedOpenHomotopyNodes"]
    additional_broadened = ["continuation-analysis--parameter-data", "continuation-analysis--identity-face-regularity", "cylindrical-comparison--actual-index-attachment"]
    classified = set(narrowed) | set(broadened) | set(additional_broadened)
    other_revised_open = [n["id"] for n in changed if n["id"] not in classified]
    assert len(narrowed) == 37 and all(x in ids and nodes[x]["status"] == "open" for x in broadened)
    ledger = {
        "schema": "v2-corrected-work-ledger-round2/v1", "state": "unapplied; no status promotions",
        "baseline_commit": MAIN_COMMIT, "baseline_milestones_sha256": sha(CURRENT),
        "historical_proposal_sha256": sha(PROPOSAL), "historical_baseline": old["computedClosure"]["before"],
        "historical_proposal": old["computedClosure"]["after"], "first_proposal_on_current_without_peer_demotion": first_on_current,
        "current_active": counts(original), "corrected_conservative": counts(active),
        "removed_original_by_status": dict(collections.Counter(n["status"] for n in removed)),
        "removed_original_ids": [n["id"] for n in removed],
        "removed_original_open_ids": [n["id"] for n in removed if n["status"] == "open"],
        "removed_original_conditional_ids": [n["id"] for n in removed if n["status"] == "conditional"],
        "removed_first_proposal_new_ids": removed_new,
        "restored_original_generic_field_ids": ["weights--characteristic-two", "weights--conservation", "weights--cubic-sum", "weights--local-involution", "weights--fixed-first", "weights--swap-other-two"],
        "new_ids": [n["id"] for n in new], "new_statuses": {n["id"]: n["status"] for n in new}, "source_candidates": source_candidates,
        "new_actions_without_implementation": missing_implementation,
        "accepted_promotions_in_this_ledger": [],
        "hypothetical_after_all_eight_separate_acceptances": {
            "open": 172, "calculation": "172 - 3 retired original Open + 11 new Open - 8 separately accepted new records",
            "not_a_current_status": True,
            "condition": "Every candidate must independently satisfy its full exact action contract and required compiler/axiom/evidence gates. No source-only or killed process is credited."},
        "current_open_scope_narrowed_ids": narrowed,
        "historical_scope_narrowed_38_ids": old["scopeNarrowedOpenNodes"],
        "already_peer_proved_old_narrowed_record_preserved": "collar-coverage--disc-slice-preglue-closeness",
        "broadened_homotopy_open_ids": broadened,
        "associated_broadened_existing_open_ids": additional_broadened,
        "other_revised_existing_open_ids": other_revised_open,
        "compact_data_inputs_retained_directly": compact_inputs,
        "compact_family_attachment_not_discharged": {"separately_counted_open_action": outgoing_id, "consumers": ["continuation-analysis--parameter-data", "cylindrical-comparison--actual-index-attachment", "transverse-test-image--compact-endpoint-regularity", "transverse-test-image--independent-weighted-retract"], "pairs": [["U", "S"], ["O", "S"], ["T", "W"]], "contract": compact_scope["common_retention"]},
        "surviving_proved_and_conditional_records_preserved_count": len(retained_nonopen),
        "surviving_proved_and_conditional_record_ids": [n["id"] for n in retained_nonopen],
        "existing_open_records_changed_count": len(changed),
        "cycle_or_missing_dependency": False,
        "limits": [
            "Open counts are not effort estimates. Thirty-seven current local actions are narrowed, while seventy-three current homotopy actions and their associated analytic/endpoint attachments remain broadened and Open. The seventy-three list is not an exhaustive count of widened contracts.",
            "Removing nineteen already-Proved records is not a reduction in remaining proof work.",
            "All original records and implementations remain preserved outside this proposed active closure.",
            "The interpolation wrapper is removed and all six prerequisites are retained directly. Actual compact Qf/Qr construction/attachment and regular selection at the outgoing true end have their own separately counted Open action. Counted homotopies and retained-weight endpoint regularity remain unconstructed.",
            "The two retired pair-square Open rows are a parent/child description of one all-stage analytic construction, not two independent saved analyses. The retained homotopy boundary types do not require a full autonomous base index-two compactification, but their own inverses, corrections and coverage remain required.",
            "Paper references and frozen layout are not activated by this structural ledger. A separate complete migration/reference/layout review is required."],
    }
    structure = {
        "schema": "v2-corrected-closure-round2/v1", "state": ledger["state"],
        "baseline_commit": MAIN_COMMIT, "counts": counts(active), "root": "target",
        "nodes": active, "removed_original_records": removed, "new_records": new,
        "updated_existing_records": [{"id": n["id"], "before": before[n["id"]], "after": n} for n in changed],
        "scope_definitions": {"local_diagonal": old["scopeDefinitions"]["localDiagonal"].replace("M+", "x₀"),
                              "compact_round_trips": compact_scope},
    }
    for name, value in [("corrected-closure-round2.json", structure), ("corrected-work-ledger-round2.json", ledger)]:
        (OUT / name).write_text(json.dumps(value, indent=2, ensure_ascii=False) + "\n")
    print(json.dumps({"current": ledger["current_active"], "first_on_current": first_on_current,
                      "corrected": ledger["corrected_conservative"], "source_candidates": len(source_candidates),
                      "new_without_implementation": missing_implementation,
                      "nonopen_preserved": len(retained_nonopen), "existing_open_changed": len(changed),
                      "narrowed_current_open": len(narrowed), "broadened_homotopies": len(broadened)}, indent=2))


if __name__ == "__main__":
    main()
