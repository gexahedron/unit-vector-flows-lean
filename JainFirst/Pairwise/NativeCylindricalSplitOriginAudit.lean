module

import all JainFirst.Pairwise.NativeCylindricalEndPlateaux
import all JainFirst.Pairwise.NativeCylindricalEndReferenceData
import all JainFirst.Pairwise.NativeCylindricalEndsAlignedReferences
import all JainFirst.Pairwise.NativeCylindricalSelectedSplitData
import all JainFirst.Pairwise.NativeCylindricalSplitCompact
import all JainFirst.Pairwise.NativeCylindricalSplitData
import all JainFirst.Pairwise.NativeCylindricalSplitProjection
import Lean

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let mods : Array Name := #[
    `JainFirst.Pairwise.NativeCylindricalEndPlateaux,
    `JainFirst.Pairwise.NativeCylindricalEndReferenceData,
    `JainFirst.Pairwise.NativeCylindricalEndsAlignedReferences,
    `JainFirst.Pairwise.NativeCylindricalSelectedSplitData,
    `JainFirst.Pairwise.NativeCylindricalSplitCompact,
    `JainFirst.Pairwise.NativeCylindricalSplitData,
    `JainFirst.Pairwise.NativeCylindricalSplitProjection]
  let required : Array (Name × Name) := #[
    (`JainFirst.Pairwise.nativeCylindricalEndHeight, `JainFirst.Pairwise.NativeCylindricalEndPlateaux),
    (`JainFirst.Pairwise.nativeCylindricalEndHeight_separated, `JainFirst.Pairwise.NativeCylindricalEndPlateaux),
    (`JainFirst.Pairwise.nativeCylindricalEndPlateau, `JainFirst.Pairwise.NativeCylindricalEndPlateaux),
    (`JainFirst.Pairwise.nativeCylindricalEndPlateau_bounds, `JainFirst.Pairwise.NativeCylindricalEndPlateaux),
    (`JainFirst.Pairwise.contDiff_nativeCylindricalEndPlateau, `JainFirst.Pairwise.NativeCylindricalEndPlateaux),
    (`JainFirst.Pairwise.nativeCylindricalEndPlateau_one, `JainFirst.Pairwise.NativeCylindricalEndPlateaux),
    (`JainFirst.Pairwise.nativeCylindricalEndPlateau_zero, `JainFirst.Pairwise.NativeCylindricalEndPlateaux),
    (`JainFirst.Pairwise.nativeCylindricalEndPlateau_other_zero, `JainFirst.Pairwise.NativeCylindricalEndPlateaux),
    (`JainFirst.Pairwise.nativeCylindricalEndNeighborhood, `JainFirst.Pairwise.NativeCylindricalEndPlateaux),
    (`JainFirst.Pairwise.isOpen_nativeCylindricalEndNeighborhood, `JainFirst.Pairwise.NativeCylindricalEndPlateaux),
    (`JainFirst.Pairwise.mem_nativeCylindricalEndNeighborhood_of_height, `JainFirst.Pairwise.NativeCylindricalEndPlateaux),
    (`JainFirst.Pairwise.nativeCylindricalEndScale_pos, `JainFirst.Pairwise.NativeCylindricalEndPlateaux),
    (`JainFirst.Pairwise.nativeCylindricalEndReferenceFamily, `JainFirst.Pairwise.NativeCylindricalEndReferenceData),
    (`JainFirst.Pairwise.nativeCylindricalEndReferenceFamily_apply, `JainFirst.Pairwise.NativeCylindricalEndReferenceData),
    (`JainFirst.Pairwise.nativeCylindricalEndReferenceData, `JainFirst.Pairwise.NativeCylindricalEndReferenceData),
    (`JainFirst.Pairwise.nativeCylindricalEndReferenceData_hamiltonian, `JainFirst.Pairwise.NativeCylindricalEndReferenceData),
    (`JainFirst.Pairwise.nativeCylindricalEndReferenceData_lower, `JainFirst.Pairwise.NativeCylindricalEndReferenceData),
    (`JainFirst.Pairwise.nativeCylindricalEndReferenceData_upper, `JainFirst.Pairwise.NativeCylindricalEndReferenceData),
    (`JainFirst.Pairwise.nativeCylindricalEndReferenceData_freeze_zero, `JainFirst.Pairwise.NativeCylindricalEndReferenceData),
    (`JainFirst.Pairwise.nativeCylindricalEndReferenceData_freeze_one, `JainFirst.Pairwise.NativeCylindricalEndReferenceData),
    (`JainFirst.Pairwise.nativeCylindricalFinalFrame_upper, `JainFirst.Pairwise.NativeCylindricalEndReferenceData),
    (`JainFirst.Pairwise.nativeCylindricalFinalFrame_common_lower, `JainFirst.Pairwise.NativeCylindricalEndReferenceData),
    (`JainFirst.Pairwise.nativeCylindricalAlignedReferences, `JainFirst.Pairwise.NativeCylindricalEndsAlignedReferences),
    (`JainFirst.Pairwise.exists_nativeCylindricalEnds_aligned_references, `JainFirst.Pairwise.NativeCylindricalEndsAlignedReferences),
    (`JainFirst.Pairwise.nativeCylindricalSelectedEndPoint, `JainFirst.Pairwise.NativeCylindricalSelectedSplitData),
    (`JainFirst.Pairwise.nativeCylindricalSelectedEndPoint_height, `JainFirst.Pairwise.NativeCylindricalSelectedSplitData),
    (`JainFirst.Pairwise.nativeCylindricalSelectedEndPoint_mem_neighborhood, `JainFirst.Pairwise.NativeCylindricalSelectedSplitData),
    (`JainFirst.Pairwise.nativeCylindricalSelectedSplitData_at_end, `JainFirst.Pairwise.NativeCylindricalSelectedSplitData),
    (`JainFirst.Pairwise.nativeCylindricalSelectedSplitData_at_moving_lower, `JainFirst.Pairwise.NativeCylindricalSelectedSplitData),
    (`JainFirst.Pairwise.NativeCylindricalSplit.compactOne, `JainFirst.Pairwise.NativeCylindricalSplitCompact),
    (`JainFirst.Pairwise.NativeCylindricalSplit.compactOne_compatible, `JainFirst.Pairwise.NativeCylindricalSplitCompact),
    (`JainFirst.Pairwise.NativeCylindricalSplit.compactTwo, `JainFirst.Pairwise.NativeCylindricalSplitCompact),
    (`JainFirst.Pairwise.NativeCylindricalSplit.compactTwo_compatible, `JainFirst.Pairwise.NativeCylindricalSplitCompact),
    (`JainFirst.Pairwise.NativeCylindricalSplit.compactStructure, `JainFirst.Pairwise.NativeCylindricalSplitCompact),
    (`JainFirst.Pairwise.NativeCylindricalSplit.compactStructure_compatible, `JainFirst.Pairwise.NativeCylindricalSplitCompact),
    (`JainFirst.Pairwise.NativeCylindricalSplit.compactOne_smooth, `JainFirst.Pairwise.NativeCylindricalSplitCompact),
    (`JainFirst.Pairwise.NativeCylindricalSplit.compactTwo_smooth, `JainFirst.Pairwise.NativeCylindricalSplitCompact),
    (`JainFirst.Pairwise.NativeCylindricalSplit.compactStructure_smooth, `JainFirst.Pairwise.NativeCylindricalSplitCompact),
    (`JainFirst.Pairwise.NativeCylindricalSplit.compactStructure_at_end, `JainFirst.Pairwise.NativeCylindricalSplitCompact),
    (`JainFirst.Pairwise.NativeCylindricalSplit.compactStructure_at_lower, `JainFirst.Pairwise.NativeCylindricalSplitCompact),
    (`JainFirst.Pairwise.NativeCylindricalSplit.planarStructure, `JainFirst.Pairwise.NativeCylindricalSplitData),
    (`JainFirst.Pairwise.NativeCylindricalSplit.planarStructure_compatible, `JainFirst.Pairwise.NativeCylindricalSplitData),
    (`JainFirst.Pairwise.NativeCylindricalSplit.ambientForm, `JainFirst.Pairwise.NativeCylindricalSplitData),
    (`JainFirst.Pairwise.NativeCylindricalSplit.verticalBlock, `JainFirst.Pairwise.NativeCylindricalSplitData),
    (`JainFirst.Pairwise.NativeCylindricalSplit.verticalBlock_smooth, `JainFirst.Pairwise.NativeCylindricalSplitData),
    (`JainFirst.Pairwise.NativeCylindricalSplit.ambientStructure, `JainFirst.Pairwise.NativeCylindricalSplitData),
    (`JainFirst.Pairwise.NativeCylindricalSplit.ambientStructure_smooth, `JainFirst.Pairwise.NativeCylindricalSplitData),
    (`JainFirst.Pairwise.NativeCylindricalSplit.ambientStructure_compatible, `JainFirst.Pairwise.NativeCylindricalSplitData),
    (`JainFirst.Pairwise.NativeCylindricalSplit.ambientFamily, `JainFirst.Pairwise.NativeCylindricalSplitData),
    (`JainFirst.Pairwise.NativeCylindricalSplit.data, `JainFirst.Pairwise.NativeCylindricalSplitData),
    (`JainFirst.Pairwise.NativeCylindricalSplit.data_hamiltonian, `JainFirst.Pairwise.NativeCylindricalSplitData),
    (`JainFirst.Pairwise.NativeCylindricalSplit.data_block, `JainFirst.Pairwise.NativeCylindricalSplitData),
    (`JainFirst.Pairwise.NativeCylindricalSplit.data_at_end, `JainFirst.Pairwise.NativeCylindricalSplitData),
    (`JainFirst.Pairwise.NativeCylindricalSplit.data_at_zeroHamiltonian_end, `JainFirst.Pairwise.NativeCylindricalSplitData),
    (`JainFirst.Pairwise.NativeCylindricalSplit.data_at_lower, `JainFirst.Pairwise.NativeCylindricalSplitData),
    (`JainFirst.Pairwise.NativeCylindricalSplit.data_planar_block, `JainFirst.Pairwise.NativeCylindricalSplitData),
    (`JainFirst.Pairwise.NativeCylindricalSplit.data_hamiltonianVectorField, `JainFirst.Pairwise.NativeCylindricalSplitData),
    (`JainFirst.Pairwise.NativeCylindricalSplit.planarProjection, `JainFirst.Pairwise.NativeCylindricalSplitProjection),
    (`JainFirst.Pairwise.NativeCylindricalSplit.planarProjection_mvfderiv, `JainFirst.Pairwise.NativeCylindricalSplitProjection),
    (`JainFirst.Pairwise.NativeCylindricalSplit.data_projection_J, `JainFirst.Pairwise.NativeCylindricalSplitProjection),
    (`JainFirst.Pairwise.NativeCylindricalSplit.data_projection_H, `JainFirst.Pairwise.NativeCylindricalSplitProjection),
    (`JainFirst.Pairwise.NativeCylindricalSplit.projected_strip_analyticAt, `JainFirst.Pairwise.NativeCylindricalSplitProjection)]
  for moduleName in mods do
    unless env.header.moduleNames.contains moduleName do
      throwError m!"Missing split implementation: {moduleName}"
  let names := env.constants.fold (init := #[]) fun acc name _ ↦
    match env.getModuleIdxFor? name with
    | none => acc
    | some idx => if mods.contains env.header.moduleNames[idx.toNat]! then acc.push name else acc
  for (name,expected) in required do
    unless env.contains name do
      throwError m!"Missing split public head: {name}"
    let some idx := env.getModuleIdxFor? name |
      throwError m!"No split public origin: {name}"
    unless env.header.moduleNames[idx.toNat]! == expected do
      throwError m!"Wrong split public origin for {name}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let some idx := env.getModuleIdxFor? name |
      throwError m!"Missing split origin for {name}"
    let origin := env.header.moduleNames[idx.toNat]!
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected split axiom in {name}: {axiomName}"
    let row := Json.mkObj [("name",toJson name.toString),
      ("module",toJson origin.toString),("private",toJson (isPrivateName name)),
      ("axioms",toJson (axioms.map Name.toString))]
    logInfo m!"END_PACKET_SPLIT_AXIOMS {row.compress}"
  for moduleName in mods do
    let count := names.filter (fun n ↦ match env.getModuleIdxFor? n with
      | none => false
      | some idx => env.header.moduleNames[idx.toNat]! == moduleName)
    unless !count.isEmpty do
      throwError m!"No declarations originating in split implementation {moduleName}"
    let reqCount := required.filter (fun p ↦ p.2 == moduleName)
    let row := Json.mkObj [("module",toJson moduleName.toString),
      ("declarations",toJson count.size),("required_public_apis",toJson reqCount.size),
      ("private",toJson (count.filter isPrivateName).size)]
    logInfo m!"END_PACKET_SPLIT_SUMMARY {row.compress}"
