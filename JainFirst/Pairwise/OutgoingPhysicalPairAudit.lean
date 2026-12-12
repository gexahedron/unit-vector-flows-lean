module

public import JainFirst.Pairwise.UpperHamiltonianData
import all JainFirst.Pairwise.UpperHamiltonianData
public import JainFirst.Pairwise.UpperHamiltonianChord
import all JainFirst.Pairwise.UpperHamiltonianChord
public import JainFirst.Pairwise.UpperHamiltonianMap
import all JainFirst.Pairwise.UpperHamiltonianMap
public import JainFirst.Pairwise.UpperHamiltonianStrips
import all JainFirst.Pairwise.UpperHamiltonianStrips
public import JainFirst.Pairwise.UpperHamiltonianWeights
import all JainFirst.Pairwise.UpperHamiltonianWeights
public import JainFirst.Pairwise.UpperHamiltonianAttachment
import all JainFirst.Pairwise.UpperHamiltonianAttachment
public import JainFirst.Pairwise.OutgoingEdgeHamiltonian
import all JainFirst.Pairwise.OutgoingEdgeHamiltonian
public import JainFirst.Pairwise.OutgoingPhysicalPair
import all JainFirst.Pairwise.OutgoingPhysicalPair
public import JainFirst.Pairwise.OutgoingSelectedFrame
import all JainFirst.Pairwise.OutgoingSelectedFrame
import Lean

/-! Check the physical outgoing pair on the native graph with its original integral brane and the same selected cylindrical parameter. -/

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 500000
set_option maxHeartbeats 5000000
#check @JainFirst.Floer.V4.UpperTransport.upperInverseTangent
#check @JainFirst.Floer.V4.UpperTransport.upperInverseTangent_apply
#check @JainFirst.Floer.V4.UpperTransport.upperInverseTangent_symm_apply
#check @JainFirst.Floer.V4.UpperTransport.upperFrameStructure
#check @JainFirst.Floer.V4.UpperTransport.contMDiff_upperFrameStructureAction
#check @JainFirst.Floer.V4.UpperTransport.upperFrameFamily
#check @JainFirst.Floer.V4.UpperTransport.upperFrameFamily_apply
#check @JainFirst.Floer.V4.UpperTransport.upperInverseTangent_area
#check @JainFirst.Floer.V4.UpperTransport.upperFrameStructure_compatible
#check @JainFirst.Floer.V4.UpperTransport.upperFrameData
#check @JainFirst.Floer.V4.UpperTransport.upper_velocity
#check @JainFirst.Floer.V4.UpperTransport.upper_complex
#check @JainFirst.Floer.V4.UpperTransport.upper_velocity_forward
#check @JainFirst.Floer.V4.UpperTransport.upper_flow
#check @JainFirst.Floer.V4.UpperTransport.upper_initial
#check @JainFirst.Floer.V4.UpperTransport.upperChordEquiv
#check @JainFirst.Floer.V4.UpperTransport.upperChordEquiv_apply
#check @JainFirst.Floer.V4.UpperTransport.forward
#check @JainFirst.Floer.V4.UpperTransport.backward
#check @JainFirst.Floer.V4.UpperTransport.forward_apply
#check @JainFirst.Floer.V4.UpperTransport.backward_apply
#check @JainFirst.Floer.V4.UpperTransport.backward_forward
#check @JainFirst.Floer.V4.UpperTransport.forward_backward
#check @JainFirst.Floer.V4.UpperTransport.stripMap_forward
#check @JainFirst.Floer.V4.UpperTransport.forward_smooth
#check @JainFirst.Floer.V4.UpperTransport.backward_smooth
#check @JainFirst.Floer.V4.UpperTransport.forward_derivatives
#check @JainFirst.Floer.V4.UpperTransport.forward_equation
#check @JainFirst.Floer.V4.UpperTransport.forward_density
#check @JainFirst.Floer.V4.UpperTransport.upperStrip
#check @JainFirst.Floer.V4.UpperTransport.lowerStrip
#check @JainFirst.Floer.V4.UpperTransport.upperStripHomeomorph
#check @JainFirst.Floer.V4.UpperTransport.upperStrip_energy
#check @JainFirst.Floer.V4.UpperTransport.upperStrip_nonstationary_iff
#check @JainFirst.Floer.V4.UpperTransport.upperMovingHomeomorph
#check @JainFirst.Floer.V4.UpperTransport.upper_translation_iff
#check @JainFirst.Floer.V4.UpperTransport.upperModuliHomeomorph
#check @JainFirst.Floer.V4.UpperTransport.upperModuliHomeomorph_mk
#check @JainFirst.Floer.V4.UpperTransport.upper_isolated_iff
#check @JainFirst.Floer.V4.UpperTransport.upperIsolatedHomeomorph
#check @JainFirst.Floer.V4.UpperTransport.upper_finite_isolated_iff
#check @JainFirst.Floer.V4.UpperTransport.movedBrane
#check @JainFirst.Floer.V4.UpperTransport.upper_endpoint_gauge
#check @JainFirst.Floer.V4.UpperTransport.upperGauge
#check @JainFirst.Floer.V4.UpperTransport.upperModuli_evaluation
#check @JainFirst.Floer.V4.UpperTransport.upper_count
#check @JainFirst.Floer.V4.UpperTransport.Attached
#check @JainFirst.Floer.V4.UpperTransport.attach_image
#check @JainFirst.Pairwise.GraphCoefficients.edgeLift
#check @JainFirst.Pairwise.GraphCoefficients.edgeLift_project
#check @JainFirst.Pairwise.GraphCoefficients.rotationLift
#check @JainFirst.Pairwise.GraphCoefficients.inverseShearLift
#check @JainFirst.Pairwise.GraphCoefficients.edgeLift_homotopy
#check @JainFirst.Pairwise.GraphCoefficients.outgoingIsotopy
#check @JainFirst.Pairwise.GraphCoefficients.outgoingIsotopy_flow
#check @JainFirst.Pairwise.GraphCoefficients.outgoingIsotopy_homeomorph
#check @JainFirst.Pairwise.GraphCoefficients.outgoing_ordered_pair
#check @JainFirst.Pairwise.GraphCoefficients.outgoing_physical_pair
#check @JainFirst.Pairwise.GraphCoefficients.outgoing_common_frame_path
#check @JainFirst.Pairwise.GraphCoefficients.outgoing_selected_frame
#check @JainFirst.Pairwise.GraphCoefficients.outgoing_graph_exponents_with_representatives
#check @JainFirst.Pairwise.GraphCoefficients.outgoing_graph_exponents


section

open JainFirst JainFirst.Pairwise JainFirst.Pairwise.GraphCoefficients JainFirst.Floer JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- This consumer spells out the outgoing smoothed sphere support, with
all untouched sphere or equator factors, directly in graph coordinates. -/
example {V E : Type} [Fintype E] [DecidableEq E] (G : Graph V E) {R : ℝ}
    (hR : 0 < R) (hsmall : R < 1 / 8) (e : E) (s : Finset E)
    (P : Floer.StripData (sphereProductForm (Dart E))) :
    let A := outgoingIsotopy hR hsmall e P
    (chordFlow A 0 0 '' G.vertexConstraint, chordFlow A 0 1 '' edgeStage (insert e s)) =
      (G.vertexConstraint, nativeTraceOutgoingStage R s e) := by
  intro A
  exact (outgoing_ordered_pair G hR hsmall e s P).trans
    (congrArg (fun U ↦ (G.vertexConstraint, U))
      (nativeTraceEndUpperSupport_outgoing hR hsmall e s))

end

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Pairwise.UpperHamiltonianData,
    `JainFirst.Pairwise.UpperHamiltonianChord,
    `JainFirst.Pairwise.UpperHamiltonianMap,
    `JainFirst.Pairwise.UpperHamiltonianStrips,
    `JainFirst.Pairwise.UpperHamiltonianWeights,
    `JainFirst.Pairwise.UpperHamiltonianAttachment,
    `JainFirst.Pairwise.OutgoingEdgeHamiltonian,
    `JainFirst.Pairwise.OutgoingPhysicalPair,
    `JainFirst.Pairwise.OutgoingSelectedFrame]
  let contracts : Array (Name × Name × Bool) := #[
    (`JainFirst.Floer.V4.UpperTransport.upperInverseTangent,
      `JainFirst.Pairwise.UpperHamiltonianData, false),
    (`JainFirst.Floer.V4.UpperTransport.upperInverseTangent_apply,
      `JainFirst.Pairwise.UpperHamiltonianData, true),
    (`JainFirst.Floer.V4.UpperTransport.upperInverseTangent_symm_apply,
      `JainFirst.Pairwise.UpperHamiltonianData, true),
    (`JainFirst.Floer.V4.UpperTransport.upperFrameStructure,
      `JainFirst.Pairwise.UpperHamiltonianData, false),
    (`JainFirst.Floer.V4.UpperTransport.contMDiff_upperFrameStructureAction,
      `JainFirst.Pairwise.UpperHamiltonianData, true),
    (`JainFirst.Floer.V4.UpperTransport.upperFrameFamily,
      `JainFirst.Pairwise.UpperHamiltonianData, false),
    (`JainFirst.Floer.V4.UpperTransport.upperFrameFamily_apply,
      `JainFirst.Pairwise.UpperHamiltonianData, true),
    (`JainFirst.Floer.V4.UpperTransport.upperInverseTangent_area,
      `JainFirst.Pairwise.UpperHamiltonianData, true),
    (`JainFirst.Floer.V4.UpperTransport.upperFrameStructure_compatible,
      `JainFirst.Pairwise.UpperHamiltonianData, true),
    (`JainFirst.Floer.V4.UpperTransport.upperFrameData,
      `JainFirst.Pairwise.UpperHamiltonianData, false),
    (`JainFirst.Floer.V4.UpperTransport.upper_velocity,
      `JainFirst.Pairwise.UpperHamiltonianData, true),
    (`JainFirst.Floer.V4.UpperTransport.upper_complex,
      `JainFirst.Pairwise.UpperHamiltonianData, true),
    (`JainFirst.Floer.V4.UpperTransport.upper_velocity_forward,
      `JainFirst.Pairwise.UpperHamiltonianChord, true),
    (`JainFirst.Floer.V4.UpperTransport.upper_flow,
      `JainFirst.Pairwise.UpperHamiltonianChord, true),
    (`JainFirst.Floer.V4.UpperTransport.upper_initial,
      `JainFirst.Pairwise.UpperHamiltonianChord, true),
    (`JainFirst.Floer.V4.UpperTransport.upperChordEquiv,
      `JainFirst.Pairwise.UpperHamiltonianChord, false),
    (`JainFirst.Floer.V4.UpperTransport.upperChordEquiv_apply,
      `JainFirst.Pairwise.UpperHamiltonianChord, true),
    (`JainFirst.Floer.V4.UpperTransport.forward,
      `JainFirst.Pairwise.UpperHamiltonianMap, false),
    (`JainFirst.Floer.V4.UpperTransport.backward,
      `JainFirst.Pairwise.UpperHamiltonianMap, false),
    (`JainFirst.Floer.V4.UpperTransport.forward_apply,
      `JainFirst.Pairwise.UpperHamiltonianMap, true),
    (`JainFirst.Floer.V4.UpperTransport.backward_apply,
      `JainFirst.Pairwise.UpperHamiltonianMap, true),
    (`JainFirst.Floer.V4.UpperTransport.backward_forward,
      `JainFirst.Pairwise.UpperHamiltonianMap, true),
    (`JainFirst.Floer.V4.UpperTransport.forward_backward,
      `JainFirst.Pairwise.UpperHamiltonianMap, true),
    (`JainFirst.Floer.V4.UpperTransport.stripMap_forward,
      `JainFirst.Pairwise.UpperHamiltonianMap, true),
    (`JainFirst.Floer.V4.UpperTransport.forward_smooth,
      `JainFirst.Pairwise.UpperHamiltonianMap, true),
    (`JainFirst.Floer.V4.UpperTransport.backward_smooth,
      `JainFirst.Pairwise.UpperHamiltonianMap, true),
    (`JainFirst.Floer.V4.UpperTransport.forward_derivatives,
      `JainFirst.Pairwise.UpperHamiltonianMap, true),
    (`JainFirst.Floer.V4.UpperTransport.forward_equation,
      `JainFirst.Pairwise.UpperHamiltonianMap, true),
    (`JainFirst.Floer.V4.UpperTransport.forward_density,
      `JainFirst.Pairwise.UpperHamiltonianMap, true),
    (`JainFirst.Floer.V4.UpperTransport.upperStrip,
      `JainFirst.Pairwise.UpperHamiltonianStrips, false),
    (`JainFirst.Floer.V4.UpperTransport.lowerStrip,
      `JainFirst.Pairwise.UpperHamiltonianStrips, false),
    (`JainFirst.Floer.V4.UpperTransport.upperStripHomeomorph,
      `JainFirst.Pairwise.UpperHamiltonianStrips, false),
    (`JainFirst.Floer.V4.UpperTransport.upperStrip_energy,
      `JainFirst.Pairwise.UpperHamiltonianStrips, true),
    (`JainFirst.Floer.V4.UpperTransport.upperStrip_nonstationary_iff,
      `JainFirst.Pairwise.UpperHamiltonianStrips, true),
    (`JainFirst.Floer.V4.UpperTransport.upperMovingHomeomorph,
      `JainFirst.Pairwise.UpperHamiltonianStrips, false),
    (`JainFirst.Floer.V4.UpperTransport.upper_translation_iff,
      `JainFirst.Pairwise.UpperHamiltonianStrips, true),
    (`JainFirst.Floer.V4.UpperTransport.upperModuliHomeomorph,
      `JainFirst.Pairwise.UpperHamiltonianStrips, false),
    (`JainFirst.Floer.V4.UpperTransport.upperModuliHomeomorph_mk,
      `JainFirst.Pairwise.UpperHamiltonianStrips, true),
    (`JainFirst.Floer.V4.UpperTransport.upper_isolated_iff,
      `JainFirst.Pairwise.UpperHamiltonianStrips, true),
    (`JainFirst.Floer.V4.UpperTransport.upperIsolatedHomeomorph,
      `JainFirst.Pairwise.UpperHamiltonianStrips, false),
    (`JainFirst.Floer.V4.UpperTransport.upper_finite_isolated_iff,
      `JainFirst.Pairwise.UpperHamiltonianStrips, true),
    (`JainFirst.Floer.V4.UpperTransport.movedBrane,
      `JainFirst.Pairwise.UpperHamiltonianWeights, false),
    (`JainFirst.Floer.V4.UpperTransport.upper_endpoint_gauge,
      `JainFirst.Pairwise.UpperHamiltonianWeights, true),
    (`JainFirst.Floer.V4.UpperTransport.upperGauge,
      `JainFirst.Pairwise.UpperHamiltonianWeights, false),
    (`JainFirst.Floer.V4.UpperTransport.upperModuli_evaluation,
      `JainFirst.Pairwise.UpperHamiltonianWeights, true),
    (`JainFirst.Floer.V4.UpperTransport.upper_count,
      `JainFirst.Pairwise.UpperHamiltonianWeights, true),
    (`JainFirst.Floer.V4.UpperTransport.Attached,
      `JainFirst.Pairwise.UpperHamiltonianAttachment, false),
    (`JainFirst.Floer.V4.UpperTransport.attach_image,
      `JainFirst.Pairwise.UpperHamiltonianAttachment, true),
    (`JainFirst.Pairwise.GraphCoefficients.edgeLift,
      `JainFirst.Pairwise.OutgoingEdgeHamiltonian, false),
    (`JainFirst.Pairwise.GraphCoefficients.edgeLift_project,
      `JainFirst.Pairwise.OutgoingEdgeHamiltonian, true),
    (`JainFirst.Pairwise.GraphCoefficients.rotationLift,
      `JainFirst.Pairwise.OutgoingEdgeHamiltonian, false),
    (`JainFirst.Pairwise.GraphCoefficients.inverseShearLift,
      `JainFirst.Pairwise.OutgoingEdgeHamiltonian, false),
    (`JainFirst.Pairwise.GraphCoefficients.edgeLift_homotopy,
      `JainFirst.Pairwise.OutgoingEdgeHamiltonian, true),
    (`JainFirst.Pairwise.GraphCoefficients.outgoingIsotopy,
      `JainFirst.Pairwise.OutgoingPhysicalPair, false),
    (`JainFirst.Pairwise.GraphCoefficients.outgoingIsotopy_flow,
      `JainFirst.Pairwise.OutgoingPhysicalPair, true),
    (`JainFirst.Pairwise.GraphCoefficients.outgoingIsotopy_homeomorph,
      `JainFirst.Pairwise.OutgoingPhysicalPair, true),
    (`JainFirst.Pairwise.GraphCoefficients.outgoing_ordered_pair,
      `JainFirst.Pairwise.OutgoingPhysicalPair, true),
    (`JainFirst.Pairwise.GraphCoefficients.outgoing_physical_pair,
      `JainFirst.Pairwise.OutgoingPhysicalPair, true),
    (`JainFirst.Pairwise.GraphCoefficients.outgoing_common_frame_path,
      `JainFirst.Pairwise.OutgoingSelectedFrame, true),
    (`JainFirst.Pairwise.GraphCoefficients.outgoing_selected_frame,
      `JainFirst.Pairwise.OutgoingSelectedFrame, true),
    (`JainFirst.Pairwise.GraphCoefficients.outgoing_graph_exponents_with_representatives,
      `JainFirst.Pairwise.OutgoingSelectedFrame, true),
    (`JainFirst.Pairwise.GraphCoefficients.outgoing_graph_exponents,
      `JainFirst.Pairwise.OutgoingSelectedFrame, true)]
  for owner in owners do
    unless env.imports.any (fun i ↦ i.module == owner && i.importAll) &&
        env.imports.any (fun i ↦ i.module == owner && i.isExported) do
      throwError m!"missing direct public or import-all view of {owner}"
  let names := (full.constants.fold (init := #[]) fun acc name _ ↦
    match full.getModuleIdxFor? name with
    | some idx => if owners.contains full.header.moduleNames[idx.toNat]! then acc.push name else acc
    | none => acc).qsort Name.quickLt
  let required := contracts.map Prod.fst
  for (head, origin, isTheorem) in contracts do
    unless names.contains head && exported.contains head && !isPrivateName head do
      throwError m!"missing public contract: {head}"
    let some idx := full.getModuleIdxFor? head
      | throwError m!"missing implementation origin: {head}"
    unless full.header.moduleNames[idx.toNat]! == origin do
      throwError m!"wrong owner of {head}"
    let some info := full.find? head
      | throwError m!"missing contract: {head}"
    match info, isTheorem with
    | .thmInfo _, true => pure ()
    | .defnInfo _, false => pure ()
    | _, _ => throwError m!"incorrect declaration kind: {head}"
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
      throwError m!"open theorem type: {head}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let some info := full.find? name
      | throwError m!"missing declaration: {name}"
    if let .axiomInfo _ := info then throwError m!"new axiom: {name}"
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError m!"unexpected axiom in {name}: {ax}"
    let some idx := full.getModuleIdxFor? name
      | throwError m!"missing declaration origin: {name}"
    let owner := full.header.moduleNames[idx.toNat]!
    let row := Json.mkObj [
      ("name", toJson name.toString), ("module", toJson owner.toString),
      ("required", toJson (required.contains name)), ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"OUTGOING_PHYSICAL_PAIR_AXIOMS {row.compress}"
  logInfo m!"OUTGOING_PHYSICAL_PAIR_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
