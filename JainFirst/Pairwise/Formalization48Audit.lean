module

import JainFirst.Pairwise.Formalization48
import all JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointCokernel
import all JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointNearbyDerivative
import all JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointSection
import all JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointZeroChart
import all JainFirst.Pairwise.CobordismFixedBoundaryFiniteStateReadout
import all JainFirst.Pairwise.CobordismFixedBoundaryFiniteTubeWindow
import all JainFirst.Pairwise.MixedStageCobordismRelativeActualPhase
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseAmbientDifference
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseCompactMapReadback
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseConnectedTrace
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseCoordinates
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseEmbeddedReadback
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseKernel
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseSelectedReturn
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseTargetCoordinates
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseTraceReadback
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedMapRecovery
import all JainFirst.Pairwise.TrineConcentrationBudget
import all JainFirst.Pairwise.TrineConcentrationBudgetFinite
import all JainFirst.Pairwise.TrineConcentrationBudgetInterior
import all JainFirst.Pairwise.TrineHeightBrokenBoundaryFinite
import all JainFirst.Pairwise.TrineHeightClosedChainIndex
import all JainFirst.Pairwise.TrineHeightCriticalEnergyCompactness
import all JainFirst.Pairwise.TrineHeightCriticalEnergyCompactnessBudget
import all JainFirst.Pairwise.TrineHeightCriticalEnergyCompactnessDisc
import all JainFirst.Pairwise.TrineHeightCrossCircleFinite
import all JainFirst.Pairwise.TrineHeightCrossCircleSymmetry
import all JainFirst.Pairwise.TrineHeightDiagonalIndexEnergy
import all JainFirst.Pairwise.TrineHeightIndexOneCompactness
import all JainFirst.Pairwise.TrineHeightIndexOneConcentration
import all JainFirst.Pairwise.TrineHeightIndexTwoCompactness
import all JainFirst.Pairwise.TrineHeightIndexTwoCompactnessSmooth
import all JainFirst.Pairwise.TrineHeightIndexTwoOffDiagonalCompactness
import all JainFirst.Pairwise.TrineHeightIndexTwoProfiles
import all JainFirst.Pairwise.TrineHeightIndexTwoProfilesSelected
import all JainFirst.Pairwise.TrineHeightProfileSmoothConvergence
import all JainFirst.Pairwise.TrineHeightProfileSmoothConvergenceFlow
import all JainFirst.Pairwise.TrineHeightProfileSmoothConvergenceHomogeneous
import all JainFirst.Pairwise.TrineHeightRelativeChainIndex
import all JainFirst.Pairwise.TrineHeightSelectedConcentrationBudget
import all JainFirst.Pairwise.TrineHeightSelectedConcentrationBudgetChain
import all JainFirst.Pairwise.TrineHeightSelectedEndpoints
import all JainFirst.Pairwise.TrineHeightWholeBrokenPairsFinite
import all JainFirst.Pairwise.TrineHeightWholeFibreFinite
import all JainFirst.Pairwise.TrineKleinHilbertHeightConstructedFiniteVertex
import all JainFirst.Pairwise.TrineKleinHilbertHeightCrossCircleFinite
import all JainFirst.Pairwise.TrineKleinHilbertHeightWholeFibreFinite
import all JainFirst.Pairwise.TrineSpatialClosedChainThom
import all JainFirst.Pairwise.TrineSpatialClosedChainThomGeometry
import all JainFirst.Pairwise.TrineSpatialRelativeChainThom
import all JainFirst.Pairwise.TrineSpatialRelativeChainThomGeometry
import Lean

/-! Exhaustive origin-module audit of new and integrated implementations, including private and generated declarations. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointCokernel,
    `JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointNearbyDerivative,
    `JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointSection,
    `JainFirst.Pairwise.CobordismFixedBoundaryFiniteJointZeroChart,
    `JainFirst.Pairwise.CobordismFixedBoundaryFiniteStateReadout,
    `JainFirst.Pairwise.CobordismFixedBoundaryFiniteTubeWindow,
    `JainFirst.Pairwise.MixedStageCobordismRelativeActualPhase,
    `JainFirst.Pairwise.MixedStageCobordismRelativePhaseAmbientDifference,
    `JainFirst.Pairwise.MixedStageCobordismRelativePhaseCompactMapReadback,
    `JainFirst.Pairwise.MixedStageCobordismRelativePhaseConnectedTrace,
    `JainFirst.Pairwise.MixedStageCobordismRelativePhaseCoordinates,
    `JainFirst.Pairwise.MixedStageCobordismRelativePhaseEmbeddedReadback,
    `JainFirst.Pairwise.MixedStageCobordismRelativePhaseKernel,
    `JainFirst.Pairwise.MixedStageCobordismRelativePhaseSelectedReturn,
    `JainFirst.Pairwise.MixedStageCobordismRelativePhaseTargetCoordinates,
    `JainFirst.Pairwise.MixedStageCobordismRelativePhaseTraceReadback,
    `JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedMapRecovery,
    `JainFirst.Pairwise.TrineConcentrationBudget,
    `JainFirst.Pairwise.TrineConcentrationBudgetFinite,
    `JainFirst.Pairwise.TrineConcentrationBudgetInterior,
    `JainFirst.Pairwise.TrineHeightBrokenBoundaryFinite,
    `JainFirst.Pairwise.TrineHeightClosedChainIndex,
    `JainFirst.Pairwise.TrineHeightCriticalEnergyCompactness,
    `JainFirst.Pairwise.TrineHeightCriticalEnergyCompactnessBudget,
    `JainFirst.Pairwise.TrineHeightCriticalEnergyCompactnessDisc,
    `JainFirst.Pairwise.TrineHeightCrossCircleFinite,
    `JainFirst.Pairwise.TrineHeightCrossCircleSymmetry,
    `JainFirst.Pairwise.TrineHeightDiagonalIndexEnergy,
    `JainFirst.Pairwise.TrineHeightIndexOneCompactness,
    `JainFirst.Pairwise.TrineHeightIndexOneConcentration,
    `JainFirst.Pairwise.TrineHeightIndexTwoCompactness,
    `JainFirst.Pairwise.TrineHeightIndexTwoCompactnessSmooth,
    `JainFirst.Pairwise.TrineHeightIndexTwoOffDiagonalCompactness,
    `JainFirst.Pairwise.TrineHeightIndexTwoProfiles,
    `JainFirst.Pairwise.TrineHeightIndexTwoProfilesSelected,
    `JainFirst.Pairwise.TrineHeightProfileSmoothConvergence,
    `JainFirst.Pairwise.TrineHeightProfileSmoothConvergenceFlow,
    `JainFirst.Pairwise.TrineHeightProfileSmoothConvergenceHomogeneous,
    `JainFirst.Pairwise.TrineHeightRelativeChainIndex,
    `JainFirst.Pairwise.TrineHeightSelectedConcentrationBudget,
    `JainFirst.Pairwise.TrineHeightSelectedConcentrationBudgetChain,
    `JainFirst.Pairwise.TrineHeightSelectedEndpoints,
    `JainFirst.Pairwise.TrineHeightWholeBrokenPairsFinite,
    `JainFirst.Pairwise.TrineHeightWholeFibreFinite,
    `JainFirst.Pairwise.TrineKleinHilbertHeightConstructedFiniteVertex,
    `JainFirst.Pairwise.TrineKleinHilbertHeightCrossCircleFinite,
    `JainFirst.Pairwise.TrineKleinHilbertHeightWholeFibreFinite,
    `JainFirst.Pairwise.TrineSpatialClosedChainThom,
    `JainFirst.Pairwise.TrineSpatialClosedChainThomGeometry,
    `JainFirst.Pairwise.TrineSpatialRelativeChainThom,
    `JainFirst.Pairwise.TrineSpatialRelativeChainThomGeometry]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Formalization 48 module was not imported: {moduleName}"
    unless names.any (fun n ↦ match env.getModuleIdxFor? n with
      | none => false
      | some idx => env.header.moduleNames[idx.toNat]!.toString == moduleName.toString) do
      throwError m!"No originating declarations in {moduleName}"
  for name in names do
    let some idx := env.getModuleIdxFor? name | throwError m!"Missing module: {name}"
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
    let entry := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson env.header.moduleNames[idx.toNat]!.toString),
      ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"FORMALIZATION48_AXIOMS {entry.compress}"
  logInfo m!"Formalization 48 axiom audit passed for {names.size} declarations."

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_relativeChain_energy_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_relativeChain_energy_index

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_profile_chain_with_concentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_profile_chain_with_concentration

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_isolated_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_isolated_finite

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_indexTwo_concentration_alternative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_indexTwo_concentration_alternative

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_accepted_whole_finite' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_accepted_whole_finite

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_accepted_constructed_finite_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_accepted_constructed_finite_vertex
