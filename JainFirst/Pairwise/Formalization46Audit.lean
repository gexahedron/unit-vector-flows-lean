module

import JainFirst.Pairwise.Formalization46
import all JainFirst.Pairwise.MixedStageCobordismRelativeActualNativeIndexSlice
import all JainFirst.Pairwise.MixedStageCobordismRelativeNativeSectionZero
import all JainFirst.Pairwise.MixedStageCobordismRelativePhysicalSlice
import all JainFirst.Pairwise.MixedStageCobordismRelativeProductLagrangians
import all JainFirst.Pairwise.MixedStageCobordismRelativeSelectedNativeIndex
import all JainFirst.Pairwise.MixedStageCobordismRelativeSelectedUniformSignedIndex
import all JainFirst.Pairwise.MixedStageCobordismRelativeTransverseNativeIndexSlice
import all JainFirst.Pairwise.MixedStageCobordismRelativeUniformSections
import all JainFirst.Pairwise.MixedStageCobordismRelativeUniformSignedIndex
import all JainFirst.Pairwise.MixedStageCobordismRelativeUniformZeroIndex
import all JainFirst.Pairwise.TrineHeightEnergyGap
import all JainFirst.Pairwise.TrineHeightFamilyParityAcceptance
import all JainFirst.Pairwise.TrineHeightFamilyRegularAcceptance
import all JainFirst.Pairwise.TrineHeightIndexOneIsolation
import all JainFirst.Pairwise.TrineHeightLowEnergyConvergence
import all JainFirst.Pairwise.TrineHeightLowEnergyProfiles
import all JainFirst.Pairwise.TrineHeightMinimumEnergy
import all JainFirst.Pairwise.TrineHeightRegularIndexPositive
import all JainFirst.Pairwise.TrineHeightSelectedBubbleFree
import all JainFirst.Pairwise.TrineHeightSelectedConservation
import all JainFirst.Pairwise.TrineHeightSelectedIndexPhase
import all JainFirst.Pairwise.TrineHeightSelectedNonempty
import all JainFirst.Pairwise.TrineHeightSelectedProfiles
import all JainFirst.Pairwise.TrineHeightSingleSelectedConvergence
import all JainFirst.Pairwise.TrineHeightSmallEnergyFiniteness
import all JainFirst.Pairwise.TrineKleinHilbertHeightAcceptedFiniteVertex
import all JainFirst.Pairwise.TrineKleinHilbertHeightAcceptedIndexData
import all JainFirst.Pairwise.TrineKleinHilbertHeightIndexPositive
import all JainFirst.Pairwise.TrineKleinHilbertHeightPairAcceptance
import all JainFirst.Pairwise.TrineSpatialCappedPhase
import all JainFirst.Pairwise.TrineSpatialCappedPhaseIndex
import all JainFirst.Pairwise.TrineSpatialNativeLocalCoverage
import all JainFirst.Pairwise.TrineSpatialNativeOpenCharts
import all JainFirst.Pairwise.TrineSpatialNativeOpenImage
import all JainFirst.Pairwise.TrineSpatialNativeOpenPhaseChart
import all JainFirst.Pairwise.TrineSpatialNativeReadoutTopology
import all JainFirst.Pairwise.TrineSpatialNativeRealizedStripChart
import all JainFirst.Pairwise.TrineSpatialNativeRecovery
import all JainFirst.Pairwise.TrineSpatialNativeRecoveryVelocity
import all JainFirst.Pairwise.TrineSpatialNativeShiftDerivative
import all JainFirst.Pairwise.TrineSpatialNativeShiftOrbit
import all JainFirst.Pairwise.TrineSpatialNativeZeroCriterion
import all JainFirst.Pairwise.TrineSpatialNativeZeroEmbedding
import all JainFirst.Pairwise.TrineSpatialNativeZeroSmallNeighborhood
import all JainFirst.Pairwise.TrineSpatialNativeZeroTopology
import Lean

/-! Exhaustive origin-module audit of new and integrated implementations, including private and generated declarations. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.MixedStageCobordismRelativeActualNativeIndexSlice,
    `JainFirst.Pairwise.MixedStageCobordismRelativeNativeSectionZero,
    `JainFirst.Pairwise.MixedStageCobordismRelativePhysicalSlice,
    `JainFirst.Pairwise.MixedStageCobordismRelativeProductLagrangians,
    `JainFirst.Pairwise.MixedStageCobordismRelativeSelectedNativeIndex,
    `JainFirst.Pairwise.MixedStageCobordismRelativeSelectedUniformSignedIndex,
    `JainFirst.Pairwise.MixedStageCobordismRelativeTransverseNativeIndexSlice,
    `JainFirst.Pairwise.MixedStageCobordismRelativeUniformSections,
    `JainFirst.Pairwise.MixedStageCobordismRelativeUniformSignedIndex,
    `JainFirst.Pairwise.MixedStageCobordismRelativeUniformZeroIndex,
    `JainFirst.Pairwise.TrineHeightEnergyGap,
    `JainFirst.Pairwise.TrineHeightFamilyParityAcceptance,
    `JainFirst.Pairwise.TrineHeightFamilyRegularAcceptance,
    `JainFirst.Pairwise.TrineHeightIndexOneIsolation,
    `JainFirst.Pairwise.TrineHeightLowEnergyConvergence,
    `JainFirst.Pairwise.TrineHeightLowEnergyProfiles,
    `JainFirst.Pairwise.TrineHeightMinimumEnergy,
    `JainFirst.Pairwise.TrineHeightRegularIndexPositive,
    `JainFirst.Pairwise.TrineHeightSelectedBubbleFree,
    `JainFirst.Pairwise.TrineHeightSelectedConservation,
    `JainFirst.Pairwise.TrineHeightSelectedIndexPhase,
    `JainFirst.Pairwise.TrineHeightSelectedNonempty,
    `JainFirst.Pairwise.TrineHeightSelectedProfiles,
    `JainFirst.Pairwise.TrineHeightSingleSelectedConvergence,
    `JainFirst.Pairwise.TrineHeightSmallEnergyFiniteness,
    `JainFirst.Pairwise.TrineKleinHilbertHeightAcceptedFiniteVertex,
    `JainFirst.Pairwise.TrineKleinHilbertHeightAcceptedIndexData,
    `JainFirst.Pairwise.TrineKleinHilbertHeightIndexPositive,
    `JainFirst.Pairwise.TrineKleinHilbertHeightPairAcceptance,
    `JainFirst.Pairwise.TrineSpatialCappedPhase,
    `JainFirst.Pairwise.TrineSpatialCappedPhaseIndex,
    `JainFirst.Pairwise.TrineSpatialNativeLocalCoverage,
    `JainFirst.Pairwise.TrineSpatialNativeOpenCharts,
    `JainFirst.Pairwise.TrineSpatialNativeOpenImage,
    `JainFirst.Pairwise.TrineSpatialNativeOpenPhaseChart,
    `JainFirst.Pairwise.TrineSpatialNativeReadoutTopology,
    `JainFirst.Pairwise.TrineSpatialNativeRealizedStripChart,
    `JainFirst.Pairwise.TrineSpatialNativeRecovery,
    `JainFirst.Pairwise.TrineSpatialNativeRecoveryVelocity,
    `JainFirst.Pairwise.TrineSpatialNativeShiftDerivative,
    `JainFirst.Pairwise.TrineSpatialNativeShiftOrbit,
    `JainFirst.Pairwise.TrineSpatialNativeZeroCriterion,
    `JainFirst.Pairwise.TrineSpatialNativeZeroEmbedding,
    `JainFirst.Pairwise.TrineSpatialNativeZeroSmallNeighborhood,
    `JainFirst.Pairwise.TrineSpatialNativeZeroTopology]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Formalization 46 module was not imported: {moduleName}"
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
    logInfo m!"FORMALIZATION46_AXIOMS {entry.compress}"
  logInfo m!"Formalization 46 axiom audit passed for {names.size} declarations."




/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialSection_zero_iff_native_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialSection_zero_iff_native_strip


/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_open_spatialSectionCharts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_open_spatialSectionCharts


/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNative_realizedStripChart_of_centerRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNative_realizedStripChart_of_centerRegular


/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_family_uniform_indexParityAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_family_uniform_indexParityAcceptance


/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_family_uniform_realizedStripChart_of_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_family_uniform_realizedStripChart_of_regular


/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_uniform_residual_pairAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_uniform_residual_pairAcceptance


/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_pairRegularityAcceptance' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_pairRegularityAcceptance


/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_pairAcceptance_with_finite_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_pairAcceptance_with_finite_vertex


/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_nonstationary_energy_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_nonstationary_energy_gap


/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_nonstationary_selected_strip_profiles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_nonstationary_selected_strip_profiles


/-- info: 'JainFirst.Pairwise.TrineAmbient.prescribedHeight_selected_finite_endpoints_energy_class' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.prescribedHeight_selected_finite_endpoints_energy_class


/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trine_sphere_of_interior_concentration' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trine_sphere_of_interior_concentration


/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSelectedStripProfile_concentration_eq_empty_of_energy_lt_two_pi' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSelectedStripProfile_concentration_eq_empty_of_energy_lt_two_pi


/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_lowEnergy_profile_chain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_lowEnergy_profile_chain


/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_actualPositiveIndex_of_regular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_actualPositiveIndex_of_regular


/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_accepted_positiveIndex_finite_vertex' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineKleinHilbertHeight_accepted_positiveIndex_finite_vertex


/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_singleSelected_tendsto_quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_singleSelected_tendsto_quotient


/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_native_cappedPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_native_cappedPhase


/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_smallEnergy_native_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_smallEnergy_native_convergence


/-- info: 'JainFirst.Pairwise.TrineAmbient.prescribedHeight_smallEnergy_native_convergence_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.prescribedHeight_smallEnergy_native_convergence_of_gap


/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_isolated_of_actualIndex_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_isolated_of_actualIndex_one


/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_smallEnergy_isolated_finite_of_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_smallEnergy_isolated_finite_of_gap


/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_nonstationary_minimum_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_prescribedHeight_nonstationary_minimum_energy
