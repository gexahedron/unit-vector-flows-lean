module

public import JainFirst.Pairwise.TrineSpatialHeightTranslationPhase
import all JainFirst.Pairwise.TrineSpatialInverseCoordinates
import all JainFirst.Pairwise.TrineSpatialNativeTranslationField
import all JainFirst.Pairwise.TrineSpatialPointPhase
import all JainFirst.Pairwise.TrineSpatialAveragedKernel
import all JainFirst.Pairwise.TrineSpatialAveragedPhase
import all JainFirst.Pairwise.TrineSpatialNativePhaseSlice
import all JainFirst.Pairwise.TrineSpatialNativeTranslationReadBounds
import all JainFirst.Pairwise.TrineSpatialNativeTranslationDecay
import all JainFirst.Pairwise.TrineSpatialNativeTranslationKernel
import all JainFirst.Pairwise.TrineSpatialNativeTranslationTrace
import all JainFirst.Pairwise.TrineSpatialNativeAmbientJets
import all JainFirst.Pairwise.TrineSpatialNativeTranslationOrbit
import all JainFirst.Pairwise.TrineSpatialHeightTranslationPhase
import Lean

/-! Exhaustive dependency audit for the actual native trine inverse,
physical phase, completed translation kernel, and common weight interval. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineSpatialInverseCoordinates,
    `JainFirst.Pairwise.TrineSpatialNativeTranslationField,
    `JainFirst.Pairwise.TrineSpatialPointPhase,
    `JainFirst.Pairwise.TrineSpatialAveragedKernel,
    `JainFirst.Pairwise.TrineSpatialAveragedPhase,
    `JainFirst.Pairwise.TrineSpatialNativePhaseSlice,
    `JainFirst.Pairwise.TrineSpatialNativeTranslationReadBounds,
    `JainFirst.Pairwise.TrineSpatialNativeTranslationDecay,
    `JainFirst.Pairwise.TrineSpatialNativeTranslationKernel,
    `JainFirst.Pairwise.TrineSpatialNativeTranslationTrace,
    `JainFirst.Pairwise.TrineSpatialNativeAmbientJets,
    `JainFirst.Pairwise.TrineSpatialNativeTranslationOrbit,
    `JainFirst.Pairwise.TrineSpatialHeightTranslationPhase]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Trine native phase module was not imported: {moduleName}"
  if names.isEmpty then
    throwError m!"Trine native phase audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Actual native trine translation phase audit passed for {names.size} declarations."

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialInverseCoordinates' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialInverseCoordinates

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialCentre_mem_residualDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialCentre_mem_residualDomain

/-- info: 'JainFirst.Pairwise.TrineAmbient.contDiffOn_trineSpatialNativeTranslationField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.contDiffOn_trineSpatialNativeTranslationField

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialTube_centre' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialTube_centre

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialTube_frame_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialTube_frame_zero

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialNativeTranslationField_eq_mfderivWithin' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialNativeTranslationField_eq_mfderivWithin

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialNativeTranslationField_eq_mfderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialNativeTranslationField_eq_mfderiv

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNativeTranslationField_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNativeTranslationField_ne_zero

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNativeTranslationTest' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNativeTranslationTest

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialPointPhase_realization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialPointPhase_realization

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialAveragedKernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialAveragedKernel

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialAveragedPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialAveragedPhase

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialInclusion_norm_sub_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialInclusion_norm_sub_le

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialTranslationOrbit_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialTranslationOrbit_readout

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNativePhaseSlice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNativePhaseSlice

/-- info: 'JainFirst.Pairwise.TrineAmbient.contDiffOn_trineSpatialNativeCentreRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.contDiffOn_trineSpatialNativeCentreRead

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNativeCentreRead_firstJet_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNativeCentreRead_firstJet_bound

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNativeTranslationField_decay_of_ambientChordJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNativeTranslationField_decay_of_ambientChordJets

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialNativeTranslationField_linearized_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialNativeTranslationField_linearized_eq_zero

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialNativeTranslationField_mem_planes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialNativeTranslationField_mem_planes

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialAmbientChordJets_of_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialAmbientChordJets_of_decay

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNativeTranslationOrbit_of_ambientChordJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNativeTranslationOrbit_of_ambientChordJets

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNativeTranslationOrbit_of_decay' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialNativeTranslationOrbit_of_decay

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_uniform_nativeTranslationPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_uniform_nativeTranslationPhase
