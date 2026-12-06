module

public import JainFirst.Pairwise.NativeCylindricalAlignedEndGeometry
public import JainFirst.Pairwise.NativeCylindricalAlignedEndCounts
public import JainFirst.Pairwise.NativeCylindricalAlignedChords
import all JainFirst.Pairwise.NativeCylindricalAlignedEndGeometry
import all JainFirst.Pairwise.NativeCylindricalAlignedEndCounts
import all JainFirst.Pairwise.NativeCylindricalAlignedChords
import Lean

/-! Exhaustive actual-origin, public-export, declaration-kind and recursive
standard-axiom audit of the aligned cylindrical chord and end geometry.
The full native paths, quotient topology and labelled weights are retained. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeCylindricalAlignedEndGeometry, #[
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incoming_end_order,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incoming_lower_constant,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incoming_constant_projection,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incoming_forbidden_empty,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incoming_forbidden_isolated_empty,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incoming_forbidden_weighted_count_zero,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.outgoing_constant_projection,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.outgoing_projection_eq_crossing]),
    (`JainFirst.Pairwise.NativeCylindricalAlignedEndCounts, #[
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.compactEnd_hamiltonian,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.shared_vertical_J,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.outgoing_vertical_J,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.outgoingChord,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.outgoingChordEquiv,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.outgoingStripHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.outgoingModuliHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.outgoingIsolatedHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.outgoing_finite_iff,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.outgoingWeightedCount,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.outgoingWeightedCount_eq,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incomingParameter,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incomingParameter_point,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incoming_vertical_J,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incomingChord,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incomingChordEquiv,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incomingStripHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incomingModuliHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incomingIsolatedHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incoming_finite_iff,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incomingWeightedCount,
      `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incomingWeightedCount_eq]),
    (`JainFirst.Pairwise.NativeCylindricalAlignedChords, #[
      `JainFirst.Pairwise.NativeCylindricalAlignedChords.chordEquivOfHamiltonian,
      `JainFirst.Pairwise.NativeCylindricalAlignedChords.chordEquivOfHamiltonian_val,
      `JainFirst.Pairwise.NativeCylindricalAlignedChords.seed_hamiltonian_eq,
      `JainFirst.Pairwise.NativeCylindricalAlignedChords.seedChordEquiv,
      `JainFirst.Pairwise.NativeCylindricalAlignedChords.seedChordEquiv_val,
      `JainFirst.Pairwise.NativeCylindricalAlignedChords.seed_chords_finite_iff,
      `JainFirst.Pairwise.NativeCylindricalAlignedChords.height_lower_support_eq_seed,
      `JainFirst.Pairwise.NativeCylindricalAlignedChords.lowerBrane_support_eq_seed,
      `JainFirst.Pairwise.NativeCylindricalAlignedChords.outgoingChords_finite,
      `JainFirst.Pairwise.NativeCylindricalAlignedChords.incomingChords_finite])]
  unless owners.size == 3 do
    throwError "Aligned cylindrical end audit must have exactly three implementation owners"
  let requiredDefinitions : Array Name := #[
    `JainFirst.Pairwise.NativeCylindricalAlignedEnds.outgoingChord,
    `JainFirst.Pairwise.NativeCylindricalAlignedEnds.outgoingChordEquiv,
    `JainFirst.Pairwise.NativeCylindricalAlignedEnds.outgoingStripHomeomorph,
    `JainFirst.Pairwise.NativeCylindricalAlignedEnds.outgoingModuliHomeomorph,
    `JainFirst.Pairwise.NativeCylindricalAlignedEnds.outgoingIsolatedHomeomorph,
    `JainFirst.Pairwise.NativeCylindricalAlignedEnds.outgoingWeightedCount,
    `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incomingParameter,
    `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incomingChord,
    `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incomingChordEquiv,
    `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incomingStripHomeomorph,
    `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incomingModuliHomeomorph,
    `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incomingIsolatedHomeomorph,
    `JainFirst.Pairwise.NativeCylindricalAlignedEnds.incomingWeightedCount,
    `JainFirst.Pairwise.NativeCylindricalAlignedChords.chordEquivOfHamiltonian,
    `JainFirst.Pairwise.NativeCylindricalAlignedChords.seedChordEquiv]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate aligned cylindrical end owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing aligned cylindrical end implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Aligned cylindrical end owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Aligned cylindrical end owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty aligned cylindrical end actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate aligned cylindrical end required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported aligned cylindrical end public head: {name}"
      if isPrivateName name then
        throwError m!"Aligned cylindrical end required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Aligned cylindrical end public head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some (.defnInfo _) =>
        unless requiredDefinitions.contains name do
          throwError m!"Required theorem was replaced by a definition: {name}"
      | some (.thmInfo _) =>
        if requiredDefinitions.contains name then
          throwError m!"Required definition was replaced by a theorem: {name}"
      | _ => throwError m!"Unexpected declaration kind for required public head: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive aligned cylindrical end axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"ALIGNED_CYLINDRICAL_END_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"ALIGNED_CYLINDRICAL_END_ORIGIN {summary.compress}"
  unless seenRequired.size == 40 do
    throwError "Aligned cylindrical end audit must check exactly 40 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"ALIGNED_CYLINDRICAL_END_SUMMARY {summary.compress}"
