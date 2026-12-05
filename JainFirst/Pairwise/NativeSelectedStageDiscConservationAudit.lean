module

public import JainFirst.Pairwise.NativeSelectedStageDiscBody
public import JainFirst.Pairwise.NativeSelectedStageDiscBodyWitness
public import JainFirst.Pairwise.NativeSelectedStageDiscConservation
public import JainFirst.Pairwise.NativeSelectedStageDiscConservationSelection
import all JainFirst.Pairwise.NativeSelectedStageDiscBody
import all JainFirst.Pairwise.NativeSelectedStageDiscBodyWitness
import all JainFirst.Pairwise.NativeSelectedStageDiscConservation
import all JainFirst.Pairwise.NativeSelectedStageDiscConservationSelection
import Lean

/-! Exhaustive actual-origin, exported-theorem and recursive standard-axiom
checking for the original graph-stage punctured body, actual first-disc
integral class and coefficient conservation, and their original selected
index-two constructor. Every private/generated declaration in all four
implementation owners is inspected; source and artifact hashes are sealed
separately by the strict compiler receipts. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeSelectedStageDiscBody, #[
      `JainFirst.Pairwise.NativeStageDiscBody.ordinaryStage_compact_body_of_exterior_mass]),
    (`JainFirst.Pairwise.NativeSelectedStageDiscBodyWitness, #[
      `JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.physicalFirstBubble_compact_body]),
    (`JainFirst.Pairwise.NativeSelectedStageDiscConservation, #[
      `JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.firstDisc_labelled_class,
      `JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.physicalFirstDisc_source_class_split,
      `JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.physicalFirstDisc_source_class,
      `JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.physicalFirstDisc_source_exponent,
      `JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.physicalFirstDisc_source_nativeWeight,
      `JainFirst.Pairwise.NativeSelectedStageFirstDisc.CriticalBoundaryProfile.physicalFirstDisc_full_conservation]),
    (`JainFirst.Pairwise.NativeSelectedStageDiscConservationSelection, #[
      `JainFirst.Pairwise.NativeSelectedStageFirstDisc.ordinaryStage_indexTwo_selected_disc_conservation])]
  unless owners.size == 4 do
    throwError "Graph-stage disc conservation audit must have exactly four implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate graph-stage disc conservation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing graph-stage disc conservation implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Graph-stage disc conservation owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Graph-stage disc conservation owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty graph-stage disc conservation actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate graph-stage disc conservation required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported graph-stage disc conservation public head: {name}"
      if isPrivateName name then
        throwError m!"Graph-stage disc conservation required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Graph-stage disc conservation public head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some (.thmInfo _) => pure ()
      | _ => throwError m!"Required graph-stage disc conservation head is not a theorem: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive graph-stage disc conservation axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_DISC_CONSERVATION_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"NATIVE_DISC_CONSERVATION_ORIGIN {summary.compress}"
  unless seenRequired.size == 9 do
    throwError "Graph-stage disc conservation audit must check exactly nine explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_DISC_CONSERVATION_SUMMARY {summary.compress}"
