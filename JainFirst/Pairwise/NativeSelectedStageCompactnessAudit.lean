module

public import JainFirst.Pairwise.NativeSelectedStageCompactnessConcentration
public import JainFirst.Pairwise.NativeSelectedStageCompactnessConvergence
public import JainFirst.Pairwise.NativeSelectedStageCompactnessFiniteness
public import JainFirst.Pairwise.NativeSelectedStageCompactnessAllStages
import all JainFirst.Pairwise.NativeSelectedStageCompactnessConcentration
import all JainFirst.Pairwise.NativeSelectedStageCompactnessConvergence
import all JainFirst.Pairwise.NativeSelectedStageCompactnessFiniteness
import all JainFirst.Pairwise.NativeSelectedStageCompactnessAllStages
import Lean

/-! Exhaustive actual-origin, exported-theorem and recursive standard-axiom
checking for actual proper-stage index-one concentration/breaking exclusion,
original native convergence and whole original isolated-fibre finiteness.
Every private/generated declaration in all four owners is inspected;
exact source and output hashes are retained by strict receipts. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeSelectedStageCompactnessConcentration, #[
      `JainFirst.Pairwise.NativeSelectedStageCompactness.ordinaryStage_indexOne_selected_profiles_singleton,
      `JainFirst.Pairwise.NativeSelectedStageCompactness.ordinaryStage_indexOne_single_selected]),
    (`JainFirst.Pairwise.NativeSelectedStageCompactnessConvergence, #[
      `JainFirst.Pairwise.NativeSelectedStageCompactness.ordinaryStage_indexOne_native_convergence]),
    (`JainFirst.Pairwise.NativeSelectedStageCompactnessFiniteness, #[
      `JainFirst.Pairwise.NativeSelectedStageCompactness.retainedRegular_selectedStage_isolated_finite]),
    (`JainFirst.Pairwise.NativeSelectedStageCompactnessAllStages, #[
      `JainFirst.Pairwise.NativeSelectedStageCompactness.originalPacket_retainedRegular_allStage_isolated_finite])]
  unless owners.size == 4 do
    throwError "Selected-stage compactness audit must have exactly four implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate selected-stage compactness owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing selected-stage compactness implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Selected-stage compactness owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Selected-stage compactness owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty selected-stage compactness actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate selected-stage compactness required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported selected-stage compactness public head: {name}"
      if isPrivateName name then
        throwError m!"Selected-stage compactness required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Selected-stage compactness public head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some (.thmInfo _) => pure ()
      | _ => throwError m!"Required selected-stage compactness head is not a theorem: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive selected-stage compactness axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"SELECTED_STAGE_COMPACTNESS_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"SELECTED_STAGE_COMPACTNESS_ORIGIN {summary.compress}"
  unless seenRequired.size == 5 do
    throwError "Selected-stage compactness audit must check exactly five explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"SELECTED_STAGE_COMPACTNESS_SUMMARY {summary.compress}"
