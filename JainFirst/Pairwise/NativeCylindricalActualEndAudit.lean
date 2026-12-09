module

public import JainFirst.Pairwise.NativeCylindricalActualEndGeometry
public import JainFirst.Pairwise.NativeCylindricalActualEndCounts
import all JainFirst.Pairwise.NativeCylindricalActualEndGeometry
import all JainFirst.Pairwise.NativeCylindricalActualEndCounts
import Lean

/-! Exhaustive actual-origin and exported-head audit of the geometric and
weighted end-count attachment to the exact constructed original cylindrical
baseline. Every originating constant, including private and generated
helpers, is checked recursively against the standard three axioms. The
original height and references are retained; regular perturbation and
analytic brane attachment are not asserted by this package. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeCylindricalActualEndGeometry, #[
      `JainFirst.Pairwise.NativeCylindricalActualEnds.shared_projection_J,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.shared_projection_H,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.compactEnd_hamiltonian,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.shared_exterior_J,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.shared_vertical_J,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.incoming_end_order,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.incoming_lower_constant,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.incoming_constant_projection,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.incoming_forbidden_empty,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.incoming_forbidden_isolated_empty,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.incoming_forbidden_weighted_count_zero,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.outgoing_constant_projection,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.outgoing_projection_eq_crossing]),
    (`JainFirst.Pairwise.NativeCylindricalActualEndCounts, #[
      `JainFirst.Pairwise.NativeCylindricalActualEnds.outgoing_vertical_J,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.outgoingChord,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.outgoingChordEquiv,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.outgoingStripHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.outgoingModuliHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.outgoingIsolatedHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.outgoing_finite_iff,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.outgoingWeightedCount,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.outgoingWeightedCount_eq,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.incomingParameter,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.incomingParameter_point,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.incoming_vertical_J,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.incomingChord,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.incomingChordEquiv,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.incomingStripHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.incomingModuliHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.incomingIsolatedHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.incoming_finite_iff,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.incomingWeightedCount,
      `JainFirst.Pairwise.NativeCylindricalActualEnds.incomingWeightedCount_eq])]
  unless owners.size == 2 do
    throwError "Actual cylindrical end attachment audit must have exactly two implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate actual cylindrical end attachment owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing actual cylindrical end attachment implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Actual cylindrical end attachment owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Actual cylindrical end attachment owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty actual cylindrical end attachment actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate actual cylindrical end attachment required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported actual cylindrical end attachment public head: {name}"
      if isPrivateName name then
        throwError m!"Actual cylindrical end attachment required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Actual cylindrical end attachment public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive actual cylindrical end attachment axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"ACTUAL_CYLINDRICAL_END_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"ACTUAL_CYLINDRICAL_END_ORIGIN {summary.compress}"
  unless seenRequired.size == 33 do
    throwError "Actual cylindrical end attachment audit must check exactly 33 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"ACTUAL_CYLINDRICAL_END_SUMMARY {summary.compress}"
