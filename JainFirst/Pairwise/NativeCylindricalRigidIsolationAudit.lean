module

public import JainFirst.Pairwise.NativeCylindricalRigidIsolation
import all JainFirst.Pairwise.NativeCylindricalRigidIsolation
import Lean

/-! Exhaustive actual-origin and exported-theorem audit for regular
index-one isolation in the original cylindrical native quotient. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owner := `JainFirst.Pairwise.NativeCylindricalRigidIsolation
  let required : Array Name := #[
    `JainFirst.Pairwise.NativeCylindricalRigid.selected_endReadoutJets,
    `JainFirst.Pairwise.NativeCylindricalRigid.selected_indexOne_isolated,
    `JainFirst.Pairwise.NativeCylindricalRigid.allStripsRegular_indexOne_isolated]
  unless required.size == 3 do
    throwError "Cylindrical rigid isolation audit must require exactly three public theorems"
  unless fullEnv.header.moduleNames.contains owner do
    throwError "Missing cylindrical rigid isolation implementation owner"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
    throwError "Cylindrical rigid isolation owner must be a direct public import"
  unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
    throwError "Cylindrical rigid isolation owner must be a direct import-all"
  let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
    match fullEnv.getModuleIdxFor? name with
    | none => acc
    | some idx =>
      if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
  if names.isEmpty then
    throwError "Cylindrical rigid isolation actual-origin inventory is empty"
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let mut seenRequired : Array Name := #[]
  for name in required do
    if seenRequired.contains name then
      throwError m!"Duplicate cylindrical rigid isolation public theorem: {name}"
    seenRequired := seenRequired.push name
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported cylindrical rigid isolation public theorem: {name}"
    if isPrivateName name then
      throwError m!"Required cylindrical rigid isolation theorem is private: {name}"
    unless names.contains name do
      throwError m!"Required cylindrical rigid isolation theorem has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | some (.thmInfo _) => pure ()
    | _ => throwError m!"Required cylindrical rigid isolation declaration is not a theorem: {name}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut observedAxioms : Array Name := #[]
  for name in names do
    let axioms ← collectAxioms name
    for axiomName in axioms do
      unless allowed.contains axiomName do
        throwError m!"Unexpected recursive cylindrical rigid isolation axiom in {name}: {axiomName}"
      unless observedAxioms.contains axiomName do
        observedAxioms := observedAxioms.push axiomName
    let row := Json.mkObj [
      ("name", toJson name.toString),
      ("module", toJson owner.toString),
      ("kind", toJson (kindOf (fullEnv.find? name).get!)),
      ("private", toJson (isPrivateName name)),
      ("required_public", toJson (required.contains name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"CYLINDRICAL_RIGID_ISOLATION_AXIOMS {row.compress}"
  let summary := Json.mkObj [
    ("module", toJson owner.toString),
    ("declarations", toJson names.size),
    ("private", toJson ((names.filter isPrivateName).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson required.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CYLINDRICAL_RIGID_ISOLATION_ORIGIN {summary.compress}"
