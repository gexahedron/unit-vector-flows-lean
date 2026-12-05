module

public import JainFirst.Pairwise.NativeCylindricalFactorContracts
import all JainFirst.Pairwise.NativeCylindricalFactorContracts
import Lean

/-!
Exhaustive actual-origin and exported-head audit of the four existing
cylindrical factor contracts on their original branes.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let required : Array (Name × Name × Bool) := #[
    (`JainFirst.Pairwise.NativeCylindricalFactor.movedLower_existingFactorMaslovArea,
      `JainFirst.Pairwise.NativeCylindricalFactorContracts, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.remaining_existingFactorMaslovArea,
      `JainFirst.Pairwise.NativeCylindricalFactorContracts, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.movedLower_existingFactorEvenPeriods,
      `JainFirst.Pairwise.NativeCylindricalFactorContracts, true),
    (`JainFirst.Pairwise.NativeCylindricalFactor.remaining_existingFactorEvenPeriods,
      `JainFirst.Pairwise.NativeCylindricalFactorContracts, true)]
  unless required.size == 4 do
    throwError "Cylindrical factor contract head count changed"
  let owners : Array Name := #[`JainFirst.Pairwise.NativeCylindricalFactorContracts]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seen : Array Name := #[]
  for owner in owners do
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing cylindrical factor contracts implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Cylindrical factor contracts owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Cylindrical factor contracts owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Cylindrical factor contracts actual-origin inventory is empty: {owner}"
    let ownerRequired := required.filter (fun row ↦ row.2.1 == owner)
    for (name, _, isTheorem) in ownerRequired do
      if seen.contains name then
        throwError m!"Duplicate cylindrical factor contracts public head: {name}"
      seen := seen.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported cylindrical factor contracts public head: {name}"
      if isPrivateName name then
        throwError m!"Required cylindrical factor contracts head is private: {name}"
      unless names.contains name do
        throwError m!"Required cylindrical factor contracts head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some (.thmInfo _) =>
        unless isTheorem do throwError m!"Required cylindrical factor contracts definition is a theorem: {name}"
      | some (.defnInfo _) =>
        if isTheorem then throwError m!"Required cylindrical factor contracts theorem is a definition: {name}"
      | _ => throwError m!"Unexpected cylindrical factor contracts declaration kind: {name}"
    let mut observedAxioms : Array Name := #[]
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive cylindrical factor contracts axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (ownerRequired.any (fun row ↦ row.1 == name))),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_CYLINDRICAL_FACTOR_CONTRACTS_AXIOMS {row.compress}"
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("required_public", toJson ownerRequired.size),
      ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"NATIVE_CYLINDRICAL_FACTOR_CONTRACTS_ORIGIN {summary.compress}"
  unless seen.size == required.size do
    throwError "Cylindrical factor contracts required-head inventory has an unrecognized owner"
