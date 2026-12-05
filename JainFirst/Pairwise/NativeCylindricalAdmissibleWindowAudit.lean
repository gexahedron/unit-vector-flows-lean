module

public import JainFirst.Pairwise.NativeCylindricalAdmissibleWindowGeometry
public import JainFirst.Pairwise.NativeCylindricalAdmissibleWindow
public import JainFirst.Pairwise.NativeCylindricalAdmissibleWindowFamily
public import JainFirst.Pairwise.NativeCylindricalAdmissibleWindowContinuation
import all JainFirst.Pairwise.NativeCylindricalAdmissibleWindowGeometry
import all JainFirst.Pairwise.NativeCylindricalAdmissibleWindow
import all JainFirst.Pairwise.NativeCylindricalAdmissibleWindowFamily
import all JainFirst.Pairwise.NativeCylindricalAdmissibleWindowContinuation
import Lean

/-! Exhaustive actual-origin, private-declaration and exported-theorem audit
for the original cylindrical boundary/chord window and its native ordinary,
moving-boundary and domain-dependent continuation applications.  The family constructor itself has its
separate implementation audit.  Every declaration recursively uses only
propext, Classical.choice and Quot.sound; exact source and artifact hashes
are checked by the external strict receipts. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeCylindricalAdmissibleWindowGeometry, #[
      `JainFirst.Pairwise.NativeCylindricalAdmissible.isCompact_commonWindow,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.windowRadius_pos,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.movingProfile_zero,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.movingProfile_one,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.movingProfile_height_bound,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.movingProfile_tail_height,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.lower_track_bounds,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.upper_track_bounds,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.intersection_mem_commonWindow,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.chord_mem_commonWindow,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.outgoing_chord_mem_commonWindow,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.incoming_chord_mem_commonWindow]),
    (`JainFirst.Pairwise.NativeCylindricalAdmissibleWindow, #[
      `JainFirst.Pairwise.NativeCylindricalAdmissible.native_strip_mem_commonWindow,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.native_continuation_mem_commonWindow,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.native_moving_mem_commonWindow]),
    (`JainFirst.Pairwise.NativeCylindricalAdmissibleWindowFamily, #[
      `JainFirst.Pairwise.NativeCylindricalAdmissible.commonWindow_compl_subset_exterior,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.window_exterior_J,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.strip_mem_commonWindow,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.outgoing_strip_mem_commonWindow,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.incoming_strip_mem_commonWindow,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.moving_mem_commonWindow]),
    (`JainFirst.Pairwise.NativeCylindricalAdmissibleWindowContinuation, #[
      `JainFirst.Pairwise.NativeCylindricalAdmissible.Family.domainContinuation_hamiltonian,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.Family.domainContinuation_complexStructure,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.Family.domainContinuation_readback,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.Family.joiningParameter_smooth,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.Family.joiningParameter_output,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.Family.joiningParameter_input,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.Family.joiningContinuation_output,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.Family.joiningContinuation_input,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.domainContinuation_hamiltonian_zero,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.domainContinuation_exterior_J,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.domainContinuation_projection_H,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.domainContinuation_mem_commonWindow,
      `JainFirst.Pairwise.NativeCylindricalAdmissible.ActualFamily.joiningContinuation_mem_commonWindow])]
  unless owners.size == 4 do
    throwError "Cylindrical window audit must have exactly four implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate cylindrical window owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing cylindrical window implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Cylindrical window owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Cylindrical window owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty cylindrical window actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate cylindrical window required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported cylindrical window public head: {name}"
      if isPrivateName name then
        throwError m!"Required cylindrical window head is private: {name}"
      unless names.contains name do
        throwError m!"Required cylindrical window head has the wrong actual owner: {name}"
      match fullEnv.find? name with
      | some (.thmInfo _) => pure ()
      | _ => throwError m!"Required cylindrical window head is not a theorem: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive cylindrical window axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"CYLINDRICAL_WINDOW_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"CYLINDRICAL_WINDOW_ORIGIN {summary.compress}"
  unless seenRequired.size == 34 do
    throwError "Cylindrical window audit must check exactly 34 explicit public theorem heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CYLINDRICAL_WINDOW_SUMMARY {summary.compress}"
