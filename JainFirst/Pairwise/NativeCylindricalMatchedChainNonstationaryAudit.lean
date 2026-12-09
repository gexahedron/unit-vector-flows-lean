module

public import JainFirst.Pairwise.NativeCylindricalMatchedChainNonstationary
import all JainFirst.Pairwise.NativeCylindricalMatchedChainNonstationary
import Lean

/-!
SOURCE-ONLY, UNEXECUTED actual-origin audit. The one implementation owner
requires both a direct public import and a direct import-all. All owner constants,
including private/generated declarations, receive recursive Std3 checking.
The three exact public theorem heads must be visible in exporting scope.
The expected source hash is metadata; a future external source guard must
check it before and after the separately authorized strict compilation.
-/

open Lean Elab Command

#check @JainFirst.Floer.endpoints_eq_of_matched_stationary_levels
#check @JainFirst.Floer.exists_nonstationary_of_matched_levels
#check @JainFirst.Pairwise.cobordismFixedBoundary_crossIncoming_matched_levels_nonstationary

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owner := `JainFirst.Pairwise.NativeCylindricalMatchedChainNonstationary
  let expectedSource := "3f207769a3d2baf4fb0715267092524944a560dd8787d4a99896228813640ac8"
  let required : Array Name := #[
    `JainFirst.Floer.endpoints_eq_of_matched_stationary_levels,
    `JainFirst.Floer.exists_nonstationary_of_matched_levels,
    `JainFirst.Pairwise.cobordismFixedBoundary_crossIncoming_matched_levels_nonstationary]
  unless required.size == 3 do
    throwError "Matched-chain required-public table must have exactly three heads"
  unless fullEnv.header.moduleNames.contains owner do
    throwError "Missing matched-chain implementation owner"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
    throwError "Matched-chain owner must be a direct public import"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
    throwError "Matched-chain owner must be a direct import-all"
  let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
    match fullEnv.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
  if names.isEmpty then
    throwError "Matched-chain actual-origin inventory is empty"
  let mut seen : Array Name := #[]
  for name in required do
    if seen.contains name then
      throwError m!"Duplicate matched-chain public head: {name}"
    seen := seen.push name
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported matched-chain public head: {name}"
    if isPrivateName name then
      throwError m!"Matched-chain required public head is private: {name}"
    unless names.contains name do
      throwError m!"Matched-chain required head has the wrong actual owner: {name}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive matched-chain axiom in {name}: {axiomName}"
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("private", toJson (isPrivateName name)),
      ("required_public", toJson (required.contains name)),
      ("source_sha256_expected", toJson expectedSource),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"NATIVE_CYL_MATCHED_CHAIN_AXIOMS {row.compress}"
  let summary := Json.mkObj [
    ("module", toJson owner.toString),
    ("declarations", toJson names.size),
    ("private", toJson ((names.filter isPrivateName).size)),
    ("required_public", toJson required.size),
    ("source_sha256_expected", toJson expectedSource)]
  logInfo m!"NATIVE_CYL_MATCHED_CHAIN_ORIGIN {summary.compress}"
