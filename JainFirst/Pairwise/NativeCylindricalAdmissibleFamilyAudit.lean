module

public import JainFirst.Pairwise.NativeCylindricalAdmissibleFreeRegion
public import JainFirst.Pairwise.NativeCylindricalAdmissibleRegion
public import JainFirst.Pairwise.NativeCylindricalAdmissibleFamily
public import JainFirst.Pairwise.NativeCylindricalAdmissibleReadback
public import JainFirst.Pairwise.NativeCylindricalAdmissibleVisits
public import JainFirst.Pairwise.NativeCylindricalAdmissibleUniversal
import all JainFirst.Pairwise.NativeCylindricalAdmissibleFreeRegion
import all JainFirst.Pairwise.NativeCylindricalAdmissibleRegion
import all JainFirst.Pairwise.NativeCylindricalAdmissibleFamily
import all JainFirst.Pairwise.NativeCylindricalAdmissibleReadback
import all JainFirst.Pairwise.NativeCylindricalAdmissibleVisits
import all JainFirst.Pairwise.NativeCylindricalAdmissibleUniversal
import Lean

/-! Exhaustive actual-origin and exported-head audit of the actual supported
cylindrical family, its complete original-data readbacks and its genuine
cross-block visits and Fredholm-relative universal surjectivity. Every
originating declaration, including private helpers,
is recursively checked against the three standard axioms. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeCylindricalAdmissibleFreeRegion, #[
      `JainFirst.Pairwise.NativeCylindricalAdmissible.freeRegion,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.freeRegion_nonempty,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.freeRegion_isOpen,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.freeRegion_closure_isCompact,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.closure_freeRegion_bounds,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.not_mem_closure_freeRegion_of_exterior,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.not_mem_freeRegion_of_boundary_time,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.not_mem_freeRegion_of_exterior,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.incoming_graph_not_mem_freeRegion,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.outgoing_graph_not_mem_freeRegion,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.not_mem_freeRegion_of_left,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.not_mem_freeRegion_of_right]),
    (`JainFirst.Pairwise.NativeCylindricalAdmissibleRegion, #[
      `JainFirst.Pairwise.NativeCylindricalAdmissible.fullAmbientInclusion_isClosedEmbedding]),
    (`JainFirst.Pairwise.NativeCylindricalAdmissibleFamily, #[
      `JainFirst.Pairwise.NativeCylindricalAdmissible.form_isSymplectic,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.exists_family,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.exists_actualFamily,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.Family.data_zero,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.Family.active_point,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.Family.boundary_readback,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.Family.exterior_readback,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.Family.incoming_graph_readback,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.Family.outgoing_graph_readback]),
    (`JainFirst.Pairwise.NativeCylindricalAdmissibleReadback, #[
      `JainFirst.Pairwise.NativeCylindricalAdmissible.Family.chordEquiv,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.Family.chordEquiv_val,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.Family.chords_finite,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.selectedEndPoint_exterior,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.selectedEndNeighborhood,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.selectedEndNeighborhood_isOpen,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.selectedEndPoint_mem_neighborhood,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.hamiltonian_zero,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.exterior_J,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.hamiltonianVectorField_zero,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.projection_H,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.at_end_neighborhood,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.at_selected_end,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.vertical_J,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.at_moving_lower,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.at_original_end,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.moving_lower_intertwines,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.incoming_chord_protected,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.outgoing_chord_protected]),
    (`JainFirst.Pairwise.NativeCylindricalAdmissibleVisits, #[
      `JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.crossIncoming_free_visit,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.crossIncoming_regular_free_visit,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.Family.crossIncoming_regular_cutoff_visit,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.exists_actualFamily_with_regular_visits]),
    (`JainFirst.Pairwise.NativeCylindricalAdmissibleUniversal, #[
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.universal_surjective_of_fredholm])]
  let requiredDefinitions : Array Name := #[
    `JainFirst.Pairwise.NativeCylindricalAdmissible.freeRegion,
    `JainFirst.Pairwise.NativeCylindricalAdmissible.Family.chordEquiv,
    `JainFirst.Pairwise.NativeCylindricalAdmissible.selectedEndNeighborhood,
    `JainFirst.Pairwise.NativeCylindricalAdmissible.bufferedWindow]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate admissible-family owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing admissible-family owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty admissible-family origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported required-public head: {name}"
      if isPrivateName name then
        throwError m!"Required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Required-public head has wrong actual owner: {name}"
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
          throwError m!"Unexpected recursive axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"ADMISSIBLE_FAMILY_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"ADMISSIBLE_FAMILY_ORIGIN {summary.compress}"
  unless seenOwners.size == 6 && seenRequired.size == 47 do
    throwError "Admissible-family audit inventory changed"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"ADMISSIBLE_FAMILY_SUMMARY {summary.compress}"
