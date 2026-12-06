module

public import JainFirst.Pairwise.NativeCylindricalProfileMass
public import JainFirst.Pairwise.NativeCylindricalProfileMassWeights
import all JainFirst.Pairwise.NativeCylindricalProfileMass
import all JainFirst.Pairwise.NativeCylindricalProfileMassWeights
import Lean

/-!
Exhaustive actual-origin and recursive standard-three axiom audit of the
retained profile/bubble mass construction and the original coefficient
consumers. Check all private/generated declarations of both implementations,
plus the exact owner, public export and theorem kind of all six required
public heads. No new axiom, sorryAx or opaque assumption is admitted.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeCylindricalProfileMass, #[
      `JainFirst.Pairwise.NativeCylindricalProfileMass.retainedData_outgoing_retainedChain,
      `JainFirst.Pairwise.NativeCylindricalProfileMass.retainedData_incoming_retainedChain,
      `JainFirst.Pairwise.NativeCylindricalProfileMass.retainedData_outgoing_profileBubbleMass,
      `JainFirst.Pairwise.NativeCylindricalProfileMass.retainedData_incoming_profileBubbleMass]),
    (`JainFirst.Pairwise.NativeCylindricalProfileMassWeights, #[
      `JainFirst.Pairwise.NativeCylindricalBroken.retained_crossIncoming_original_exponents_of_energyIndex,
      `JainFirst.Pairwise.NativeCylindricalBroken.retained_crossIncoming_original_weights_of_energyIndex])]
  unless owners.size == 2 do
    throwError "Retained profile mass audit must have exactly two implementation origins"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate retained cylindrical profile-mass owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing retained cylindrical profile-mass implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Retained cylindrical profile-mass owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Retained cylindrical profile-mass owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty retained cylindrical profile-mass actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate retained cylindrical profile-mass required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported retained cylindrical profile-mass public head: {name}"
      if isPrivateName name then
        throwError m!"Retained cylindrical profile-mass required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Retained cylindrical profile-mass public head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some (.thmInfo _) => pure ()
      | _ => throwError m!"Profile mass required-public head is not a theorem: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive retained cylindrical profile-mass axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_CYLINDRICAL_PROFILE_MASS_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"NATIVE_CYLINDRICAL_PROFILE_MASS_ORIGIN {summary.compress}"
  unless seenRequired.size == 6 do
    throwError "Retained profile mass audit must check exactly six public theorem heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_CYLINDRICAL_PROFILE_MASS_SUMMARY {summary.compress}"
