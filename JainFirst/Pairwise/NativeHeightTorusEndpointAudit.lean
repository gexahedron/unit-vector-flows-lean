module

public import JainFirst.Pairwise.NativeHeightTorusEndpoint
import all JainFirst.Pairwise.NativeHeightTorusEndpoint
import Lean

/-! Exhaustive actual-origin, explicit exported-head and recursive standard-axiom audit
of the actual native determinant attachment to the existing completed torus endpoint
and its unchanged frozen structure on the same retained height datum. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeHeightTorusEndpoint, #[
      `JainFirst.Pairwise.NativeHeightTorus.endpointPreimageClass_eq,
      `JainFirst.Pairwise.NativeHeightTorus.endpointMaslov_eq_native,
      `JainFirst.Pairwise.NativeHeightTorus.roundEndpointAcceptance,
      `JainFirst.Pairwise.NativeHeightTorus.frozenEndpointAcceptance,
      `JainFirst.Pairwise.NativeHeightTorus.selectedEndpointAcceptance])]
  unless owners.size == 1 do
    throwError "Native height torus endpoint audit must have exactly one implementation owner"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate native height torus endpoint owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing native height torus endpoint implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Native height torus endpoint owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Native height torus endpoint owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty native height torus endpoint actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate native height torus endpoint required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported native height torus endpoint public head: {name}"
      if isPrivateName name then
        throwError m!"Native height torus endpoint required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Native height torus endpoint public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive native height torus endpoint axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_HEIGHT_TORUS_ENDPOINT_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"NATIVE_HEIGHT_TORUS_ENDPOINT_ORIGIN {summary.compress}"
  unless seenRequired.size == 5 do
    throwError "Native height torus endpoint audit must check exactly five explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_HEIGHT_TORUS_ENDPOINT_SUMMARY {summary.compress}"
