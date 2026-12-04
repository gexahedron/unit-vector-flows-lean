module

public import JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData
public import JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
public import JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex
import all JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex
import Lean

/-!
# Supplemental actual-origin audit of the unchanged native ambient extension

SOURCE ONLY; uncompiled. The old implementation and old audit are unchanged.
The exact original 74 required heads retain their original actual owners.
Every originating constant, including private/generated declarations, is
recursively checked against Std3. Public heads must also exist in the
exporting environment. Source hashes are metadata only: a future external
pre/post source guard must enforce the exact source bytes.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let modules : Array Name := #[
    `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData,
    `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData,
    `JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex]
  let expectedRequired : Array Nat := #[25, 31, 18]
  let sourceHashes : Array String := #[
    "5e6344a0ccb60c601f6a6c2e83dd56f12201c402ed5dc49b9662d2a1874e4917",
    "1e2f429375d1370ae1a9db0418ba939d91845d3fe76bc0b7e2f3aab1d1b592f8",
    "64938ea44a5869223b410bc2fca91191b1990ab2af99d9a1c2ce1c66429411e9"]
  let required : Array (Name × Name) := #[
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.compactForm, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.edgeForm, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.toCompactProduct, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.toCompactProduct_apply, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.toCompactProduct_symm_apply, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.toCompactProduct_derivative, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.toCompactProduct_mpullback, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.edgeStructure, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.structure_smooth, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.structure_compatible, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.family, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.data, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.data_hamiltonian, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.data_block, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.data_at_end, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.data_at_lower, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.data_planar_block, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.data_hamiltonianVectorField, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.data_at_selected_end, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.data_at_moving_lower, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.planarProjection, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.planarProjection_mvfderiv, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.data_projection_J, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.data_projection_H, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalEdgeFirst.projected_strip_analyticAt, `JainFirst.Pairwise.NativeCylindricalEdgeFirstSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.compactStructure, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.compactStructure_smooth, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.compactStructure_compatible, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.compactFamily, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.compactData, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.compactData_hamiltonian, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.compactData_hamiltonian_original, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.compactData_freezeSmooth, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.compactData_intertwines, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.compactData_common_lower, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.compactLower_compatible, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalReference, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalHeightData, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalFinalData, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalFinalData_hamiltonian, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalFinalData_common_lower, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalLower, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalFinalData_freeze_zero, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.endIndex, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.actualCompactEnds, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.actualCompactLower, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.actualCompactLower_compatible, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.actualCompactEnds_lower, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.actualSharedData, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.actualSharedData_hamiltonian, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.actualSharedData_at_selected_end, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.actualSharedData_at_moving_lower, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.actualSharedData_moving_lower_intertwines, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.actualSharedData_projected_strip_analyticAt, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.originalFinalData_upper, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalOriginalEnds.exists_actualSharedData_with_original_spectral_ends, `JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData),
    (`JainFirst.Pairwise.NativeCylindricalReindex.RemainingDart, `JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex),
    (`JainFirst.Pairwise.NativeCylindricalReindex.Compact, `JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex),
    (`JainFirst.Pairwise.NativeCylindricalReindex.compactModel, `JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex),
    (`JainFirst.Pairwise.NativeCylindricalReindex.compactForm, `JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex),
    (`JainFirst.Pairwise.NativeCylindricalReindex.coordinates, `JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex),
    (`JainFirst.Pairwise.NativeCylindricalReindex.assemble, `JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex),
    (`JainFirst.Pairwise.NativeCylindricalReindex.coordinates_assemble, `JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex),
    (`JainFirst.Pairwise.NativeCylindricalReindex.assemble_coordinates, `JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex),
    (`JainFirst.Pairwise.NativeCylindricalReindex.contMDiff_coordinates, `JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex),
    (`JainFirst.Pairwise.NativeCylindricalReindex.contMDiff_assemble, `JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex),
    (`JainFirst.Pairwise.NativeCylindricalReindex.coordinateDiffeomorph, `JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex),
    (`JainFirst.Pairwise.NativeCylindricalReindex.coordinateDiffeomorph_apply, `JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex),
    (`JainFirst.Pairwise.NativeCylindricalReindex.coordinateDiffeomorph_symm_apply, `JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex),
    (`JainFirst.Pairwise.NativeCylindricalReindex.coordinates_derivative, `JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex),
    (`JainFirst.Pairwise.NativeCylindricalReindex.assemble_derivative, `JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex),
    (`JainFirst.Pairwise.NativeCylindricalReindex.coordinates_area, `JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex),
    (`JainFirst.Pairwise.NativeCylindricalReindex.coordinates_mpullback, `JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex),
    (`JainFirst.Pairwise.NativeCylindricalReindex.assemble_mpullback, `JainFirst.Pairwise.NativeCylindricalSelectedEdgeReindex)]
  unless modules.size == 3 && expectedRequired.size == 3 && sourceHashes.size == 3 do
    throwError "Ambient-extension audit must have exactly three owner contracts"
  unless required.size == 74 do
    throwError "Ambient-extension required-public table must have exactly 74 heads"
  let names := (fullEnv.constants.fold (init := (#[] : Array Name)) fun acc name _ ↦
    match fullEnv.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if modules.contains fullEnv.header.moduleNames[idx.toNat]! then acc.push name else acc).qsort Name.quickLt
  let mut seen : Array Name := #[]
  for (name, expectedOwner) in required do
    if seen.contains name then
      throwError m!"Duplicate ambient-extension required public head: {name}"
    seen := seen.push name
    unless modules.contains expectedOwner do
      throwError m!"Required ambient-extension owner is outside the three-owner contract: {expectedOwner}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported ambient-extension public head: {name}"
    if isPrivateName name then
      throwError m!"Required ambient-extension public head is private: {name}"
    let some idx := fullEnv.getModuleIdxFor? name |
      throwError m!"No actual origin for ambient-extension public head: {name}"
    unless fullEnv.header.moduleNames[idx.toNat]! == expectedOwner && names.contains name do
      throwError m!"Wrong actual owner for ambient-extension public head: {name}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut ownersSeen : Array Name := #[]
  for i in [:modules.size] do
    let owner := modules[i]!
    if ownersSeen.contains owner then
      throwError m!"Duplicate ambient-extension owner: {owner}"
    ownersSeen := ownersSeen.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing ambient-extension implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Ambient-extension owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Ambient-extension owner must also be a direct import-all: {owner}"
    let own := names.filter fun name ↦
      match fullEnv.getModuleIdxFor? name with
      | none => false
      | some idx => fullEnv.header.moduleNames[idx.toNat]! == owner
    if own.isEmpty then
      throwError m!"Empty ambient-extension actual-origin inventory: {owner}"
    let ownRequired := required.filter fun entry ↦ entry.2 == owner
    unless ownRequired.size == expectedRequired[i]! do
      throwError m!"Wrong required-public count for ambient-extension owner: {owner}"
    for name in own do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive ambient-extension axiom in {name}: {axiomName}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (ownRequired.any fun entry ↦ entry.1 == name)),
        ("source_sha256_expected", toJson sourceHashes[i]!),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_CYL_AMBIENT_EXTENSION_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson own.size),
      ("private", toJson ((own.filter isPrivateName).size)),
      ("required_public", toJson ownRequired.size),
      ("source_sha256_expected", toJson sourceHashes[i]!)]
    logInfo m!"NATIVE_CYL_AMBIENT_EXTENSION_ORIGIN {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson modules.size),
    ("declarations", toJson names.size),
    ("required_public", toJson required.size)]
  logInfo m!"NATIVE_CYL_AMBIENT_EXTENSION_SUMMARY {summary.compress}"
