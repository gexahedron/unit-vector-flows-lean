module

public import JainFirst.Pairwise.GraphVertexProductData
import all JainFirst.Pairwise.GraphVertexProductData
import Lean

/-! Source-only actual-owner audit for the three exact constructor/readout heads.
The expected source hash is metadata; a future external execution guard must
bind the original source and import artifacts before and after compilation. -/

open Lean Elab Command

#check @JainFirst.Pairwise.GraphCoefficients.vertexProductStripData
#check @JainFirst.Pairwise.GraphCoefficients.vertexProductStripData_hamiltonian
#check @JainFirst.Pairwise.GraphCoefficients.vertexProductStripData_structure

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owner := `JainFirst.Pairwise.GraphVertexProductData
  let expectedSource := "e9d47267b113d54878bfcee762098c8b11340c97b76c80fbdff36cb3c0be2abd"
  let required : Array Name := #[
    `JainFirst.Pairwise.GraphCoefficients.vertexProductStripData,
    `JainFirst.Pairwise.GraphCoefficients.vertexProductStripData_hamiltonian,
    `JainFirst.Pairwise.GraphCoefficients.vertexProductStripData_structure]
  unless required.size == 3 do
    throwError "Vertex product required-public table must have exactly three heads"
  unless fullEnv.header.moduleNames.contains owner do
    throwError "Missing vertex-product implementation owner"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
    throwError "Vertex-product owner must be a direct public import"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
    throwError "Vertex-product owner must be a direct import-all"
  let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
    match fullEnv.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
  if names.isEmpty then
    throwError "Vertex-product actual-origin inventory is empty"
  let mut seen : Array Name := #[]
  for name in required do
    if seen.contains name then
      throwError m!"Duplicate vertex-product public head: {name}"
    seen := seen.push name
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported vertex-product public head: {name}"
    if isPrivateName name then
      throwError m!"Required vertex-product head is private: {name}"
    unless names.contains name do
      throwError m!"Required vertex-product head has the wrong actual owner: {name}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive vertex-product axiom in {name}: {axiomName}"
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("private", toJson (isPrivateName name)),
      ("required_public", toJson (required.contains name)),
      ("source_sha256_expected", toJson expectedSource),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"GRAPH_VERTEX_PRODUCT_AXIOMS {row.compress}"
  let summary := Json.mkObj [
    ("module", toJson owner.toString),
    ("declarations", toJson names.size),
    ("private", toJson ((names.filter isPrivateName).size)),
    ("required_public", toJson required.size),
    ("source_sha256_expected", toJson expectedSource)]
  logInfo m!"GRAPH_VERTEX_PRODUCT_ORIGIN {summary.compress}"
