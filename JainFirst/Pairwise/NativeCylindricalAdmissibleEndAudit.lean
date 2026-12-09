module

public import JainFirst.Pairwise.NativeCylindricalAdmissibleEndGeometry
public import JainFirst.Pairwise.NativeCylindricalAdmissibleEndCounts
import all JainFirst.Pairwise.NativeCylindricalAdmissibleEndGeometry
import all JainFirst.Pairwise.NativeCylindricalAdmissibleEndCounts
import Lean

/-! Exhaustive actual-origin and exported-head audit of the geometric and
weighted end-count attachments to every member of the constructed original
cylindrical family. All private and generated declarations are recursively
checked against the standard three axioms. The original full quotients,
height, references and labelled evaluations remain unchanged. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.NativeCylindricalAdmissibleEndGeometry, #[
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incoming_end_order,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incoming_lower_constant,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incoming_constant_projection,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incoming_forbidden_empty,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incoming_forbidden_isolated_empty,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incoming_forbidden_weighted_count_zero,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.outgoing_constant_projection,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.outgoing_projection_eq_crossing]),
    (`JainFirst.Pairwise.NativeCylindricalAdmissibleEndCounts, #[
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.shared_vertical_J,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.outgoing_vertical_J,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.outgoingChord,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.outgoingChordEquiv,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.outgoingStripHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.outgoingModuliHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.outgoingIsolatedHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.outgoing_finite_iff,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.outgoingWeightedCount,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.outgoingWeightedCount_eq,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incomingParameter,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incomingParameter_point,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incoming_vertical_J,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incomingChord,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incomingChordEquiv,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incomingStripHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incomingModuliHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incomingIsolatedHomeomorph,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incoming_finite_iff,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incomingWeightedCount,
      `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incomingWeightedCount_eq])]
  unless owners.size == 2 do
    throwError "Admissible cylindrical end attachment audit must have exactly two implementation owners"
  let requiredDefinitions : Array Name := #[
    `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.outgoingChord,
    `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.outgoingChordEquiv,
    `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.outgoingStripHomeomorph,
    `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.outgoingModuliHomeomorph,
    `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.outgoingIsolatedHomeomorph,
    `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.outgoingWeightedCount,
    `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incomingParameter,
    `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incomingChord,
    `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incomingChordEquiv,
    `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incomingStripHomeomorph,
    `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incomingModuliHomeomorph,
    `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incomingIsolatedHomeomorph,
    `JainFirst.Pairwise.NativeCylindricalAdmissibleEnds.incomingWeightedCount]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate admissible cylindrical end attachment owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing admissible cylindrical end attachment implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Admissible cylindrical end attachment owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Admissible cylindrical end attachment owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty admissible cylindrical end attachment actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate admissible cylindrical end attachment required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported admissible cylindrical end attachment public head: {name}"
      if isPrivateName name then
        throwError m!"Admissible cylindrical end attachment required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Admissible cylindrical end attachment public head has the wrong actual owner: {name}"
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
          throwError m!"Unexpected recursive admissible cylindrical end attachment axiom in {name}: {axiomName}"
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
  unless seenRequired.size == 29 do
    throwError "Admissible cylindrical end attachment audit must check exactly 29 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"ACTUAL_CYLINDRICAL_END_SUMMARY {summary.compress}"
