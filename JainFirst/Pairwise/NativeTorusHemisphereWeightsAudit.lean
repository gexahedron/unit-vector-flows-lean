module

public import JainFirst.Pairwise.NativeTorusHemisphereWeights
import all JainFirst.Pairwise.NativeTorusHemisphereWeights
import Lean

/-! Exhaustive actual-origin/exported-head audit of native torus hemisphere
coefficient calibration, including private and generated declarations. Recursive
axioms are restricted to propext, Classical.choice and Quot.sound. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeTorusHemisphereWeights, #[
      `JainFirst.Pairwise.NativeTorusWeights.nativeTorusReassociation,
      `JainFirst.Pairwise.NativeTorusWeights.nativeTorusReassociation_projection,
      `JainFirst.Pairwise.NativeTorusWeights.nativeTorusRoundPair,
      `JainFirst.Pairwise.NativeTorusWeights.nativeTorusRoundPair_comp_pole,
      `JainFirst.Pairwise.NativeTorusWeights.nativeTorusPoleDegree_roundClass,
      `JainFirst.Pairwise.NativeTorusWeights.nativeTorusHemisphereClass,
      `JainFirst.Pairwise.NativeTorusWeights.nativeTorusHemisphereClass_reassociation,
      `JainFirst.Pairwise.NativeTorusWeights.nativeTorusPoleDegree_hemisphere,
      `JainFirst.Pairwise.NativeTorusWeights.nativeTorusDegrees_hemisphere,
      `JainFirst.Pairwise.NativeTorusWeights.nativeTorusCharacter_hemisphere,
      `JainFirst.Pairwise.NativeTorusWeights.nativeBranes_hemisphere,
      `JainFirst.Pairwise.NativeTorusWeights.nativePolygonEvaluation_hemisphere,
      `JainFirst.Pairwise.NativeTorusWeights.nativeBranes_inverse_circulation_hemisphere])]
  unless owners.size == 1 do
    throwError "Native torus hemisphere weight audit must have exactly one implementation owner"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate native torus hemisphere weight owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing native torus hemisphere weight implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Native torus hemisphere weight owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Native torus hemisphere weight owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty native torus hemisphere weight actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate native torus hemisphere weight required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported native torus hemisphere weight public head: {name}"
      if isPrivateName name then
        throwError m!"Native torus hemisphere weight required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Native torus hemisphere weight public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive native torus hemisphere weight axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_TORUS_HEMISPHERE_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"NATIVE_TORUS_HEMISPHERE_ORIGIN {summary.compress}"
  unless seenRequired.size == 13 do
    throwError "Native torus hemisphere weight audit must check exactly 13 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_TORUS_HEMISPHERE_SUMMARY {summary.compress}"
