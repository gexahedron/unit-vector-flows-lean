module

public import JainFirst.Unconditional.CylindricalAlignedMembers.Construction
public import JainFirst.Unconditional.CylindricalAlignedMembers.Frozen
public import JainFirst.Unconditional.CylindricalAlignedMembers.Readback
public import JainFirst.Unconditional.CylindricalAlignedMembers.Protection
public import JainFirst.Unconditional.CylindricalAlignedMembers.FredholmStatements
public import JainFirst.Unconditional.CylindricalAlignedMembers.FredholmSections
public import JainFirst.Unconditional.CylindricalAlignedMembers.Fredholm
public import JainFirst.Unconditional.CylindricalAlignedMembers.Chords
public import JainFirst.Unconditional.CylindricalAlignedMembers.Geometry
import all JainFirst.Unconditional.CylindricalAlignedMembers.Construction
import all JainFirst.Unconditional.CylindricalAlignedMembers.Frozen
import all JainFirst.Unconditional.CylindricalAlignedMembers.Readback
import all JainFirst.Unconditional.CylindricalAlignedMembers.Protection
import all JainFirst.Unconditional.CylindricalAlignedMembers.FredholmStatements
import all JainFirst.Unconditional.CylindricalAlignedMembers.FredholmSections
import all JainFirst.Unconditional.CylindricalAlignedMembers.Fredholm
import all JainFirst.Unconditional.CylindricalAlignedMembers.Chords
import all JainFirst.Unconditional.CylindricalAlignedMembers.Geometry
import Lean

/-! Exhaustive actual-origin, public-export, declaration-kind and recursive
standard-axiom audit of the retained two-parameter cylindrical construction,
its common frozen set, and the ordinary-strip Fredholm window consumers.
This inventory is disjoint from the core and end-support audits. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Unconditional.CylindricalAlignedMembers.Construction, #[
      `JainFirst.Unconditional.CylindricalAlignedMembers.references,
      `JainFirst.Unconditional.CylindricalAlignedMembers.memberHeight_eq,
      `JainFirst.Unconditional.CylindricalAlignedMembers.memberFinalData,
      `JainFirst.Unconditional.CylindricalAlignedMembers.memberFinal_eq,
      `JainFirst.Unconditional.CylindricalAlignedMembers.memberFinal_lower,
      `JainFirst.Unconditional.CylindricalAlignedMembers.memberFinal_upper,
      `JainFirst.Unconditional.CylindricalAlignedMembers.memberCompactEnds_eq,
      `JainFirst.Unconditional.CylindricalAlignedMembers.memberCylinder,
      `JainFirst.Unconditional.CylindricalAlignedMembers.memberCylinder_zero,
      `JainFirst.Unconditional.CylindricalAlignedMembers.memberFamily,
      `JainFirst.Unconditional.CylindricalAlignedMembers.memberData,
      `JainFirst.Unconditional.CylindricalAlignedMembers.memberData_zero,
      `JainFirst.Unconditional.CylindricalAlignedMembers.memberData_zero_zero,
      `JainFirst.Unconditional.CylindricalAlignedMembers.retainedFamily,
      `JainFirst.Unconditional.CylindricalAlignedMembers.retainedData]),
    (`JainFirst.Unconditional.CylindricalAlignedMembers.Frozen, #[
      `JainFirst.Unconditional.CylindricalAlignedMembers.compactVariation,
      `JainFirst.Unconditional.CylindricalAlignedMembers.frozenSet,
      `JainFirst.Unconditional.CylindricalAlignedMembers.frozenSet_isClosed,
      `JainFirst.Unconditional.CylindricalAlignedMembers.compactEnds_eq_zero_off_variation,
      `JainFirst.Unconditional.CylindricalAlignedMembers.retainedData_frozen,
      `JainFirst.Unconditional.CylindricalAlignedMembers.retainedData_frozen_seed]),
    (`JainFirst.Unconditional.CylindricalAlignedMembers.Readback, #[
      `JainFirst.Unconditional.CylindricalAlignedMembers.retainedData_hamiltonian_zero,
      `JainFirst.Unconditional.CylindricalAlignedMembers.retainedData_original_end,
      `JainFirst.Unconditional.CylindricalAlignedMembers.retainedData_original_end_neighborhood,
      `JainFirst.Unconditional.CylindricalAlignedMembers.retainedData_moving_lower,
      `JainFirst.Unconditional.CylindricalAlignedMembers.retainedData_strip_mem_commonWindow]),
    (`JainFirst.Unconditional.CylindricalAlignedMembers.Protection, #[
      `JainFirst.Unconditional.CylindricalAlignedMembers.compactVariation_eq,
      `JainFirst.Unconditional.CylindricalAlignedMembers.compactVariation_closure_eq,
      `JainFirst.Unconditional.CylindricalAlignedMembers.outgoingChord_not_mem_frozenSet,
      `JainFirst.Unconditional.CylindricalAlignedMembers.incomingChord_not_mem_frozenSet]),
    (`JainFirst.Unconditional.CylindricalAlignedMembers.FredholmStatements, #[
      `JainFirst.Unconditional.CylindricalAlignedMembers.retained_seed_endpoints,
      `JainFirst.Unconditional.CylindricalAlignedMembers.retained_seed_chords_finite,
      `JainFirst.Unconditional.CylindricalAlignedMembers.JointCountWindow,
      `JainFirst.Unconditional.CylindricalAlignedMembers.JointCountCap,
      `JainFirst.Unconditional.CylindricalAlignedMembers.JointFamilySelection]),
    (`JainFirst.Unconditional.CylindricalAlignedMembers.FredholmSections, #[
      `JainFirst.Unconditional.CylindricalAlignedMembers.joint_outgoing_window_of_protected_chords,
      `JainFirst.Unconditional.CylindricalAlignedMembers.joint_incoming_window_of_protected_chords]),
    (`JainFirst.Unconditional.CylindricalAlignedMembers.Fredholm, #[
      `JainFirst.Unconditional.CylindricalAlignedMembers.joint_outgoing_window,
      `JainFirst.Unconditional.CylindricalAlignedMembers.joint_incoming_window,
      `JainFirst.Unconditional.CylindricalAlignedMembers.joint_ordinary_sections,
      `JainFirst.Unconditional.CylindricalAlignedMembers.joint_count_cap,
      `JainFirst.Unconditional.CylindricalAlignedMembers.joint_familySelection_of_window,
      `JainFirst.Unconditional.CylindricalAlignedMembers.joint_familySelection_exists,
      `JainFirst.Unconditional.CylindricalAlignedMembers.joint_selection_cap]),
    (`JainFirst.Unconditional.CylindricalAlignedMembers.Chords, #[
      `JainFirst.Unconditional.CylindricalAlignedMembers.retainedData_outgoing_chords_finite,
      `JainFirst.Unconditional.CylindricalAlignedMembers.retainedData_incoming_chords_finite]),
    (`JainFirst.Unconditional.CylindricalAlignedMembers.Geometry, #[
      `JainFirst.Unconditional.CylindricalAlignedMembers.retainedData_incoming_lower_constant,
      `JainFirst.Unconditional.CylindricalAlignedMembers.retainedData_incoming_constant_projection,
      `JainFirst.Unconditional.CylindricalAlignedMembers.retainedData_incoming_forbidden_empty,
      `JainFirst.Unconditional.CylindricalAlignedMembers.retainedData_outgoing_constant_projection,
      `JainFirst.Unconditional.CylindricalAlignedMembers.retainedData_outgoing_projection_eq_crossing])]
  unless owners.size == 9 do
    throwError "Aligned cylindrical members audit must have exactly nine implementation owners"
  let requiredDefinitions : Array Name := #[
    `JainFirst.Unconditional.CylindricalAlignedMembers.references,
    `JainFirst.Unconditional.CylindricalAlignedMembers.memberFinalData,
    `JainFirst.Unconditional.CylindricalAlignedMembers.memberCylinder,
    `JainFirst.Unconditional.CylindricalAlignedMembers.memberFamily,
    `JainFirst.Unconditional.CylindricalAlignedMembers.memberData,
    `JainFirst.Unconditional.CylindricalAlignedMembers.retainedFamily,
    `JainFirst.Unconditional.CylindricalAlignedMembers.retainedData,
    `JainFirst.Unconditional.CylindricalAlignedMembers.compactVariation,
    `JainFirst.Unconditional.CylindricalAlignedMembers.frozenSet,
    `JainFirst.Unconditional.CylindricalAlignedMembers.JointCountWindow,
    `JainFirst.Unconditional.CylindricalAlignedMembers.JointCountCap,
    `JainFirst.Unconditional.CylindricalAlignedMembers.JointFamilySelection]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate aligned cylindrical members owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing aligned cylindrical members implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Aligned cylindrical members owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Aligned cylindrical members owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty aligned cylindrical members actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate aligned cylindrical members required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported aligned cylindrical members public head: {name}"
      if isPrivateName name then
        throwError m!"Aligned cylindrical members required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Aligned cylindrical members public head has the wrong actual owner: {name}"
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
          throwError m!"Unexpected recursive aligned cylindrical members axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"ALIGNED_CYLINDRICAL_MEMBERS_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"ALIGNED_CYLINDRICAL_MEMBERS_ORIGIN {summary.compress}"
  unless seenRequired.size == 51 do
    throwError "Aligned cylindrical members audit must check exactly 51 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"ALIGNED_CYLINDRICAL_MEMBERS_SUMMARY {summary.compress}"
