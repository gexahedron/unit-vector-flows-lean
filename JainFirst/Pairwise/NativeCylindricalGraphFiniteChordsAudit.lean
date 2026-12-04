module

public import JainFirst.Pairwise.NativeCylindricalGraphFiniteChords
public import JainFirst.Pairwise.NativeCylindricalGraphSelectedHeight
import all JainFirst.Pairwise.NativeCylindricalGraphFiniteChords
import all JainFirst.Pairwise.NativeCylindricalGraphSelectedHeight
import Lean

/-! Exhaustive actual-origin, exported-head, and recursive standard-three-axiom audit
of complete cylindrical incoming generator enumeration and the single selected
height application. Every private/generated declaration of both implementation
origins is included. No isolated-strip finiteness or regularity is inferred. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeCylindricalGraphFiniteChords, #[
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingParameter_injective,
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingGraphChord_crossing,
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingGraphChordFibreUnionEquiv,
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingGraphChordsEquiv,
      `JainFirst.Pairwise.NativeCylindricalGraph.outgoingGraphChord_finite,
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingGraphChord_finite,
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingGraphChord_finite_iff,
      `JainFirst.Pairwise.NativeCylindricalGraph.incomingGraphChord_card]),
    (`JainFirst.Pairwise.NativeCylindricalGraphSelectedHeight, #[
      `JainFirst.Pairwise.NativeCylindricalGraph.originalMovedLower,
      `JainFirst.Pairwise.NativeCylindricalGraph.originalMovedLower_eq_finalLower,
      `JainFirst.Pairwise.NativeCylindricalGraph.originalFinalData_finite_chords,
      `JainFirst.Pairwise.NativeCylindricalGraph.originalUpper_eq_endRange,
      `JainFirst.Pairwise.NativeCylindricalGraph.selectedHeight_originalEnd_finite,
      `JainFirst.Pairwise.NativeCylindricalGraph.selectedHeight_outgoing_finite,
      `JainFirst.Pairwise.NativeCylindricalGraph.selectedHeight_incoming_finite,
      `JainFirst.Pairwise.NativeCylindricalGraph.exists_selectedHeight_all_finite])]
  unless owners.size == 2 do
    throwError "Cylindrical full generator audit must have exactly two implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate cylindrical full generator owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing cylindrical full generator implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Cylindrical full generator owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Cylindrical full generator owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty cylindrical full generator actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate cylindrical full generator required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported cylindrical full generator public head: {name}"
      if isPrivateName name then
        throwError m!"Cylindrical full generator required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Cylindrical full generator public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive cylindrical full generator axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"CYLINDRICAL_FULL_GENERATOR_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"CYLINDRICAL_FULL_GENERATOR_ORIGIN {summary.compress}"
  unless seenRequired.size == 16 do
    throwError "Cylindrical full generator audit must check exactly 16 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CYLINDRICAL_FULL_GENERATOR_SUMMARY {summary.compress}"
