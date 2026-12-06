module

public import JainFirst.Pairwise.NativeCylindricalProfileMassUnconditional
public import JainFirst.Pairwise.NativeCylindricalProfileMassSelected
import all JainFirst.Pairwise.NativeCylindricalProfileMassUnconditional
import all JainFirst.Pairwise.NativeCylindricalProfileMassSelected
import Lean

/-!
Exhaustive actual-origin and recursive standard-three axiom audit of the
unconditional retained mass/index assembly and the original selected
no-concentration theorem. Check every private/generated declaration of
both implementations, plus the exact owner, public export and declared
kind of all eleven required public heads (nine theorems and two predicate
definitions). The earlier construction/weight audit remains separate and
unchanged. No new axiom, sorryAx or opaque assumption is admitted.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeCylindricalProfileMassUnconditional, #[
      `JainFirst.Pairwise.NativeCylindricalProfileMassUnconditional.retainedData_outgoing_retainedChain,
      `JainFirst.Pairwise.NativeCylindricalProfileMassUnconditional.retainedData_outgoing_profileBubbleMass,
      `JainFirst.Pairwise.NativeCylindricalProfileMassUnconditional.retainedData_outgoing_retainedChain_indexNonpos,
      `JainFirst.Pairwise.NativeCylindricalProfileMassUnconditional.retainedData_incoming_retainedChain,
      `JainFirst.Pairwise.NativeCylindricalProfileMassUnconditional.retainedData_incoming_profileBubbleMass,
      `JainFirst.Pairwise.NativeCylindricalProfileMassUnconditional.retainedData_incoming_retainedChain_indexNonpos]),
    (`JainFirst.Pairwise.NativeCylindricalProfileMassSelected, #[
      `JainFirst.Pairwise.NativeCylindricalProfileMassSelected.SelectedStageCrossIncomingNoConcentration,
      `JainFirst.Pairwise.NativeCylindricalProfileMassSelected.SelectedStageProfileConcentrationEmpty,
      `JainFirst.Pairwise.NativeCylindricalProfileMassSelected.selectedStageCrossIncomingNoConcentration,
      `JainFirst.Pairwise.NativeCylindricalProfileMassSelected.selectedStageProfileConcentrationEmpty,
      `JainFirst.Pairwise.NativeCylindricalProfileMassSelected.select_originalPacket_regularCylindricalMembers_noConcentration])]
  let definitions : Array Name := #[
    `JainFirst.Pairwise.NativeCylindricalProfileMassSelected.SelectedStageCrossIncomingNoConcentration,
    `JainFirst.Pairwise.NativeCylindricalProfileMassSelected.SelectedStageProfileConcentrationEmpty]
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
      if definitions.contains name then
        match fullEnv.find? name with
        | some (.defnInfo _) => pure ()
        | _ => throwError m!"Selected profile mass required-public definition has the wrong kind: {name}"
      else
        match fullEnv.find? name with
        | some (.thmInfo _) => pure ()
        | _ => throwError m!"Selected profile mass required-public theorem has the wrong kind: {name}"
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
      logInfo m!"NATIVE_CYLINDRICAL_PROFILE_MASS_SELECTED_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"NATIVE_CYLINDRICAL_PROFILE_MASS_SELECTED_ORIGIN {summary.compress}"
  unless seenRequired.size == 11 && definitions.size == 2 &&
      definitions.all (fun name ↦ seenRequired.contains name) do
    throwError "Retained profile mass audit must check exactly nine public theorems and two public definitions"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("required_theorems", toJson (seenRequired.size - definitions.size)),
    ("required_definitions", toJson definitions.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_CYLINDRICAL_PROFILE_MASS_SELECTED_SUMMARY {summary.compress}"
