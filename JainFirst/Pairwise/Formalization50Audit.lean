module

import JainFirst.Pairwise.Formalization50
import all JainFirst.Floer.V4.PairExistence.SpatialSpliceFixedInverse
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedShiftDerivative
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedShiftFamily
import all JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedShiftOrbit
import all JainFirst.Pairwise.TrineHeightGluingCorrectedFamily
import all JainFirst.Pairwise.TrineHeightGluingCorrection
import all JainFirst.Pairwise.TrineHeightGluingFixedWeight
import all JainFirst.Pairwise.TrineHeightGluingInverse
import all JainFirst.Pairwise.TrineHeightGluingInverseCoefficients
import all JainFirst.Pairwise.TrineHeightGluingInverseOperators
import all JainFirst.Pairwise.TrineHeightGluingLocalModels
import all JainFirst.Pairwise.TrineHeightGluingNonlinearBackground
import all JainFirst.Pairwise.TrineHeightGluingNonlinearData
import all JainFirst.Pairwise.TrineHeightGluingNonlinearNeck
import all JainFirst.Pairwise.TrineHeightGluingNonlinearNewton
import all JainFirst.Pairwise.TrineHeightGluingNonlinearTube
import all JainFirst.Pairwise.TrineHeightGluingOffset
import all JainFirst.Pairwise.TrineHeightGluingOffsetData
import all JainFirst.Pairwise.TrineHeightGluingOffsetResidual
import all JainFirst.Pairwise.TrineHeightGluingOffsetUniform
import all JainFirst.Pairwise.TrineHeightGluingPatchConstruction
import all JainFirst.Pairwise.TrineHeightGluingPatchTube
import all JainFirst.Pairwise.TrineHeightGluingStationary
import all JainFirst.Pairwise.TrineKleinHilbertHeightGluingCorrection
import all JainFirst.Pairwise.TrineSpatialGluingCommutatorActual
import all JainFirst.Pairwise.TrineSpatialGluingCommutatorModels
import all JainFirst.Pairwise.TrineSpatialGluingCommutatorNonlinear
import all JainFirst.Pairwise.TrineSpatialGluingCommutatorReadback
import all JainFirst.Pairwise.TrineSpatialGluingCommutatorTails
import all JainFirst.Pairwise.TrineSpatialGluingFixedWeight
import all JainFirst.Pairwise.TrineSpatialGluingFixedWeightCoefficients
import all JainFirst.Pairwise.TrineSpatialGluingFixedWeightGauge
import all JainFirst.Pairwise.TrineSpatialGluingFixedWeightModel
import all JainFirst.Pairwise.TrineSpatialGluingFixedWeightProjection
import all JainFirst.Pairwise.TrineSpatialGluingNonlinearBackground
import all JainFirst.Pairwise.TrineSpatialGluingNonlinearEquation
import all JainFirst.Pairwise.TrineSpatialGluingNonlinearReadout
import all JainFirst.Pairwise.TrineSpatialGluingNonlinearTails
import all JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole
import all JainFirst.Pairwise.TrineSpatialGluingOffsetReadout
import all JainFirst.Pairwise.TrineSpatialGluingPatchActual
import all JainFirst.Pairwise.TrineSpatialGluingPatchBounds
import all JainFirst.Pairwise.TrineSpatialGluingPatchFeatures
import all JainFirst.Pairwise.TrineSpatialGluingPatchMaps
import all JainFirst.Pairwise.TrineSpatialGluingStationaryComparison
import all JainFirst.Pairwise.TrineSpatialGluingStationaryCovariance
import all JainFirst.Pairwise.TrineSpatialGluingStationaryFeatures
import Lean

/-! Exhaustive origin-module audit of new and repaired implementations, including private and generated declarations. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Floer.V4.PairExistence.SpatialSpliceFixedInverse,
    `JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedShiftDerivative,
    `JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedShiftFamily,
    `JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedShiftOrbit,
    `JainFirst.Pairwise.TrineHeightGluingCorrectedFamily,
    `JainFirst.Pairwise.TrineHeightGluingCorrection,
    `JainFirst.Pairwise.TrineHeightGluingFixedWeight,
    `JainFirst.Pairwise.TrineHeightGluingInverse,
    `JainFirst.Pairwise.TrineHeightGluingInverseCoefficients,
    `JainFirst.Pairwise.TrineHeightGluingInverseOperators,
    `JainFirst.Pairwise.TrineHeightGluingLocalModels,
    `JainFirst.Pairwise.TrineHeightGluingNonlinearBackground,
    `JainFirst.Pairwise.TrineHeightGluingNonlinearData,
    `JainFirst.Pairwise.TrineHeightGluingNonlinearNeck,
    `JainFirst.Pairwise.TrineHeightGluingNonlinearNewton,
    `JainFirst.Pairwise.TrineHeightGluingNonlinearTube,
    `JainFirst.Pairwise.TrineHeightGluingOffset,
    `JainFirst.Pairwise.TrineHeightGluingOffsetData,
    `JainFirst.Pairwise.TrineHeightGluingOffsetResidual,
    `JainFirst.Pairwise.TrineHeightGluingOffsetUniform,
    `JainFirst.Pairwise.TrineHeightGluingPatchConstruction,
    `JainFirst.Pairwise.TrineHeightGluingPatchTube,
    `JainFirst.Pairwise.TrineHeightGluingStationary,
    `JainFirst.Pairwise.TrineKleinHilbertHeightGluingCorrection,
    `JainFirst.Pairwise.TrineSpatialGluingCommutatorActual,
    `JainFirst.Pairwise.TrineSpatialGluingCommutatorModels,
    `JainFirst.Pairwise.TrineSpatialGluingCommutatorNonlinear,
    `JainFirst.Pairwise.TrineSpatialGluingCommutatorReadback,
    `JainFirst.Pairwise.TrineSpatialGluingCommutatorTails,
    `JainFirst.Pairwise.TrineSpatialGluingFixedWeight,
    `JainFirst.Pairwise.TrineSpatialGluingFixedWeightCoefficients,
    `JainFirst.Pairwise.TrineSpatialGluingFixedWeightGauge,
    `JainFirst.Pairwise.TrineSpatialGluingFixedWeightModel,
    `JainFirst.Pairwise.TrineSpatialGluingFixedWeightProjection,
    `JainFirst.Pairwise.TrineSpatialGluingNonlinearBackground,
    `JainFirst.Pairwise.TrineSpatialGluingNonlinearEquation,
    `JainFirst.Pairwise.TrineSpatialGluingNonlinearReadout,
    `JainFirst.Pairwise.TrineSpatialGluingNonlinearTails,
    `JainFirst.Pairwise.TrineSpatialGluingNonlinearWhole,
    `JainFirst.Pairwise.TrineSpatialGluingOffsetReadout,
    `JainFirst.Pairwise.TrineSpatialGluingPatchActual,
    `JainFirst.Pairwise.TrineSpatialGluingPatchBounds,
    `JainFirst.Pairwise.TrineSpatialGluingPatchFeatures,
    `JainFirst.Pairwise.TrineSpatialGluingPatchMaps,
    `JainFirst.Pairwise.TrineSpatialGluingStationaryComparison,
    `JainFirst.Pairwise.TrineSpatialGluingStationaryCovariance,
    `JainFirst.Pairwise.TrineSpatialGluingStationaryFeatures]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Formalization 50 module was not imported: {moduleName}"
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
    logInfo m!"FORMALIZATION50_AXIOMS {entry.compress}"
  logInfo m!"Formalization 50 axiom audit passed for {names.size} declarations."

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_isolatedPairInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_isolatedPairInverse

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_nonlinearTube_offsets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_nonlinearTube_offsets

/-- info: 'JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.exists_weakCorrections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.exists_weakCorrections

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_isolatedPairWeakCorrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_isolatedPairWeakCorrection

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_accepted_whole_finite_weakCorrections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_accepted_whole_finite_weakCorrections
