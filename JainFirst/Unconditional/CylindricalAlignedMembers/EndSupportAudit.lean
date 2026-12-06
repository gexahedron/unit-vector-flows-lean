module

public import JainFirst.Unconditional.CylindricalAlignedMembers.EndSupportFrozen
public import JainFirst.Unconditional.CylindricalAlignedMembers.EndSupport
public import JainFirst.Unconditional.CylindricalAlignedMembers.EndSupportCoordinates
public import JainFirst.Unconditional.CylindricalAlignedMembers.EndSupportCylindrical
import all JainFirst.Unconditional.CylindricalAlignedMembers.EndSupportFrozen
import all JainFirst.Unconditional.CylindricalAlignedMembers.EndSupport
import all JainFirst.Unconditional.CylindricalAlignedMembers.EndSupportCoordinates
import all JainFirst.Unconditional.CylindricalAlignedMembers.EndSupportCylindrical
import Lean

/-! Exhaustive actual-origin, exported-head, declaration-kind and recursive
standard-axiom audit of the exact common end support and original complete
cylindrical chord protection. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Unconditional.CylindricalAlignedMembers.EndSupportFrozen, #[
      `JainFirst.Unconditional.CylindricalAlignedMembers.finalFrame_tangentEndomorphism_eq_of_hamiltonian,
      `JainFirst.Unconditional.CylindricalAlignedMembers.supportFinalData,
      `JainFirst.Unconditional.CylindricalAlignedMembers.support_seedFlow_eq,
      `JainFirst.Unconditional.CylindricalAlignedMembers.endFrozenNeighborhood,
      `JainFirst.Unconditional.CylindricalAlignedMembers.isOpen_endFrozenNeighborhood,
      `JainFirst.Unconditional.CylindricalAlignedMembers.supportFinalData_eq_seed_of_time,
      `JainFirst.Unconditional.CylindricalAlignedMembers.supportFinalData_eq_seed_of_collar,
      `JainFirst.Unconditional.CylindricalAlignedMembers.supportFinalData_eq_zero_of_frozen]),
    (`JainFirst.Unconditional.CylindricalAlignedMembers.EndSupport, #[
      `JainFirst.Unconditional.CylindricalAlignedMembers.endVariation,
      `JainFirst.Unconditional.CylindricalAlignedMembers.endSupport,
      `JainFirst.Unconditional.CylindricalAlignedMembers.stageEndSupport,
      `JainFirst.Unconditional.CylindricalAlignedMembers.isClosed_endSupport,
      `JainFirst.Unconditional.CylindricalAlignedMembers.endVariation_subset_time,
      `JainFirst.Unconditional.CylindricalAlignedMembers.endSupport_subset_time,
      `JainFirst.Unconditional.CylindricalAlignedMembers.isCompact_endSupport,
      `JainFirst.Unconditional.CylindricalAlignedMembers.endVariation_disjoint_frozen,
      `JainFirst.Unconditional.CylindricalAlignedMembers.endSupport_disjoint_frozen,
      `JainFirst.Unconditional.CylindricalAlignedMembers.not_mem_endSupport_of_frozen,
      `JainFirst.Unconditional.CylindricalAlignedMembers.finalFrame_eq_zero_off_endSupport,
      `JainFirst.Unconditional.CylindricalAlignedMembers.seedChord_finish_frozen,
      `JainFirst.Unconditional.CylindricalAlignedMembers.seedFinalChord_frozen,
      `JainFirst.Unconditional.CylindricalAlignedMembers.seedFinalChord_not_mem_endSupport,
      `JainFirst.Unconditional.CylindricalAlignedMembers.memberChord_finish_frozen,
      `JainFirst.Unconditional.CylindricalAlignedMembers.memberFinalChord_frozen,
      `JainFirst.Unconditional.CylindricalAlignedMembers.memberFinalChord_not_mem_endSupport]),
    (`JainFirst.Unconditional.CylindricalAlignedMembers.EndSupportCoordinates, #[
      `JainFirst.Unconditional.CylindricalAlignedMembers.compactEndVariation,
      `JainFirst.Unconditional.CylindricalAlignedMembers.compactEndSupport,
      `JainFirst.Unconditional.CylindricalAlignedMembers.isClosed_compactEndSupport,
      `JainFirst.Unconditional.CylindricalAlignedMembers.compactEndVariation_subset_full,
      `JainFirst.Unconditional.CylindricalAlignedMembers.compactEndSupport_subset_full,
      `JainFirst.Unconditional.CylindricalAlignedMembers.compactEndSupport_subset_time,
      `JainFirst.Unconditional.CylindricalAlignedMembers.isCompact_compactEndSupport,
      `JainFirst.Unconditional.CylindricalAlignedMembers.compactFinal_eq_zero_off_support,
      `JainFirst.Unconditional.CylindricalAlignedMembers.compactSeedChord_not_mem_support,
      `JainFirst.Unconditional.CylindricalAlignedMembers.compactFinalChord_not_mem_support]),
    (`JainFirst.Unconditional.CylindricalAlignedMembers.EndSupportCylindrical, #[
      `JainFirst.Unconditional.CylindricalAlignedMembers.cylindricalChord_not_mem_compactEndSupport,
      `JainFirst.Unconditional.CylindricalAlignedMembers.outgoingChord_not_mem_compactEndSupport,
      `JainFirst.Unconditional.CylindricalAlignedMembers.incomingChord_point_of_re,
      `JainFirst.Unconditional.CylindricalAlignedMembers.incomingChord_not_mem_compactEndSupport])]
  unless owners.size == 4 do
    throwError "End support audit must have exactly four implementation owners"
  let requiredDefinitions : Array Name := #[
    `JainFirst.Unconditional.CylindricalAlignedMembers.supportFinalData,
    `JainFirst.Unconditional.CylindricalAlignedMembers.endFrozenNeighborhood,
    `JainFirst.Unconditional.CylindricalAlignedMembers.endVariation,
    `JainFirst.Unconditional.CylindricalAlignedMembers.endSupport,
    `JainFirst.Unconditional.CylindricalAlignedMembers.stageEndSupport,
    `JainFirst.Unconditional.CylindricalAlignedMembers.compactEndVariation,
    `JainFirst.Unconditional.CylindricalAlignedMembers.compactEndSupport]
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate actual end support owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing actual end support implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Actual end support owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Actual end support owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty actual end support actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate actual end support required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported actual end support public head: {name}"
      if isPrivateName name then
        throwError m!"Actual end support required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Actual end support public head has the wrong actual owner: {name}"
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
          throwError m!"Unexpected recursive actual end support axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"ACTUAL_END_SUPPORT_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"ACTUAL_END_SUPPORT_ORIGIN {summary.compress}"
  unless seenRequired.size == 39 do
    throwError "Actual end support audit must check exactly 39 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"ACTUAL_END_SUPPORT_SUMMARY {summary.compress}"
