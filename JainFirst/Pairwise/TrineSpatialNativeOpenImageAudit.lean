module

public import JainFirst.Pairwise.TrineSpatialNativeOpenImage
public import JainFirst.Pairwise.TrineSpatialNativeLocalCoverage
import all JainFirst.Pairwise.TrineSpatialNativeReadoutTopology
import all JainFirst.Pairwise.TrineSpatialNativeZeroTopology
import all JainFirst.Pairwise.TrineSpatialNativeZeroSmallNeighborhood
import all JainFirst.Pairwise.TrineSpatialNativeZeroEmbedding
import all JainFirst.Pairwise.TrineSpatialNativeZeroCriterion
import all JainFirst.Pairwise.TrineSpatialNativeRecovery
import all JainFirst.Pairwise.TrineSpatialNativeLocalCoverage
import all JainFirst.Pairwise.TrineSpatialNativeOpenImage
import Lean

/-! Check every declaration contributing to actual native open trine charts. -/

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialTube_continuous_readout' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialTube_continuous_readout

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialTube_isEmbedding_sectionMaps' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialTube_isEmbedding_sectionMaps

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialTube_zero_mem_of_map_dist_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialTube_zero_mem_of_map_dist_lt

/-- info: 'JainFirst.Pairwise.TrineAmbient.trineSpatialSection_zero_iff_native_strip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.trineSpatialSection_zero_iff_native_strip

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialTube_native_map_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialTube_native_map_ball

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_spatialLocalCoverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineHeight_family_uniform_spatialLocalCoverage

/-- info: 'JainFirst.Pairwise.TrineAmbient.exists_trineSpatialSectionZero_nonstationary_openEmbedding_of_native_map_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineAmbient.exists_trineSpatialSectionZero_nonstationary_openEmbedding_of_native_map_ball

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let modules : Array Name := #[
    `JainFirst.Pairwise.TrineSpatialNativeReadoutTopology,
    `JainFirst.Pairwise.TrineSpatialNativeZeroTopology,
    `JainFirst.Pairwise.TrineSpatialNativeZeroSmallNeighborhood,
    `JainFirst.Pairwise.TrineSpatialNativeZeroEmbedding,
    `JainFirst.Pairwise.TrineSpatialNativeZeroCriterion,
    `JainFirst.Pairwise.TrineSpatialNativeRecovery,
    `JainFirst.Pairwise.TrineSpatialNativeLocalCoverage,
    `JainFirst.Pairwise.TrineSpatialNativeOpenImage]
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if modules.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for moduleName in modules do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Native trine open-image audit did not import {moduleName}"
  if names.isEmpty then
    throwError m!"Native trine open-image audit found no declarations"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    for axiomName in (← collectAxioms name) do
      unless allowed.contains axiomName do
        throwError m!"Unexpected axiom in {name}: {axiomName}"
  logInfo m!"Native trine open-image audit passed for {names.size} declarations."
