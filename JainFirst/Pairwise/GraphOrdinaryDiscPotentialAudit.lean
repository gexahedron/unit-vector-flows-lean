module

public import JainFirst.Pairwise.GraphOrdinaryDiscPotential
import all JainFirst.Pairwise.GraphOrdinaryDiscPotential
import Lean

/-! Exhaustive actual-origin/exported-head/standard-three-axiom audit. Original physical image maps, full relative classes, marked quotients, finite fibres and coefficient weights are retained. The image index is the genuine original determinant transported through its actual inverse pair map; no independent target determinant calibration or new regular-family selection is inferred. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.GraphOrdinaryDiscPotential, #[
      `JainFirst.Pairwise.OrdinaryNativePotentials.boundaryStructure_eq_round,
      `JainFirst.Pairwise.OrdinaryNativePotentials.lowerFibre_finite,
      `JainFirst.Pairwise.OrdinaryNativePotentials.upperFibre_finite,
      `JainFirst.Pairwise.OrdinaryNativePotentials.lowerPotential_eq_zero,
      `JainFirst.Pairwise.OrdinaryNativePotentials.upperPotential_eq_zero,
      `JainFirst.Pairwise.OrdinaryNativePotentials.boundaryPotentials_cancel,
      `JainFirst.Pairwise.OrdinaryNativePotentials.boundaryPotentials_generic_cancel,
      `JainFirst.Pairwise.OrdinaryNativePotentials.finalFrameLowerStructure,
      `JainFirst.Pairwise.OrdinaryNativePotentials.finalFrameUpperStructure,
      `JainFirst.Pairwise.OrdinaryNativePotentials.finalFrameLowerFibre_finite,
      `JainFirst.Pairwise.OrdinaryNativePotentials.finalFrameUpperFibre_finite,
      `JainFirst.Pairwise.OrdinaryNativePotentials.finalFrameLowerPotential_eq_zero,
      `JainFirst.Pairwise.OrdinaryNativePotentials.finalFrameUpperPotential_eq_zero,
      `JainFirst.Pairwise.OrdinaryNativePotentials.finalFrameBoundaryPotentials_cancel,
      `JainFirst.Pairwise.OrdinaryNativePotentials.finalFrameBoundaryPotentials_generic_cancel])]
  unless owners.size == 1 do
    throwError "GraphOrdinaryDiscPotentialAudit audit must have exactly 1 implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate GraphOrdinaryDiscPotentialAudit owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing GraphOrdinaryDiscPotentialAudit implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"GraphOrdinaryDiscPotentialAudit owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"GraphOrdinaryDiscPotentialAudit owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty GraphOrdinaryDiscPotentialAudit actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate GraphOrdinaryDiscPotentialAudit required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported GraphOrdinaryDiscPotentialAudit public head: {name}"
      if isPrivateName name then
        throwError m!"GraphOrdinaryDiscPotentialAudit required-public head is private: {name}"
      unless names.contains name do
        throwError m!"GraphOrdinaryDiscPotentialAudit public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive GraphOrdinaryDiscPotentialAudit axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"GRAPH_ORDINARY_DISC_POTENTIAL_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"GRAPH_ORDINARY_DISC_POTENTIAL_ORIGIN {summary.compress}"
  unless seenRequired.size == 15 do
    throwError "GraphOrdinaryDiscPotentialAudit audit must check exactly 15 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"GRAPH_ORDINARY_DISC_POTENTIAL_SUMMARY {summary.compress}"
