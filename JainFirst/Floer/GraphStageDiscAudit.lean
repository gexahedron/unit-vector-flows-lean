module

public import JainFirst.Floer.GraphStageDiscClass
public import JainFirst.Floer.GraphStageDiscProjection
public import JainFirst.Floer.GraphStageDiscGeometry
public import JainFirst.Floer.GraphStageDiscSupport
import all JainFirst.Floer.GraphStageDiscClass
import all JainFirst.Floer.GraphStageDiscProjection
import all JainFirst.Floer.GraphStageDiscGeometry
import all JainFirst.Floer.GraphStageDiscSupport
import Lean

/-! Exhaustive actual-origin and exported-head audit of the actual graph stage
hemisphere insertion, literal projected discs, physical area classification and
whole original map/full relative-class reconstruction. Private and generated
declarations are included. Only the standard three recursive axioms are permitted.
This audit does not assert native determinant-Maslov calibration or Sobolev charts. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Floer.GraphStageDiscClass, #[
      `JainFirst.Floer.V4.graphStageEquatorFactor,
      `JainFirst.Floer.V4.graphStageEquatorFactor_apply,
      `JainFirst.Floer.V4.graphStageEquatorFactor_comp_projection,
      `JainFirst.Floer.V4.continuous_graphStageEquatorFactor_uncurry,
      `JainFirst.Floer.V4.graphStageEquatorFactor_homologyMap_eq_of_path,
      `JainFirst.Floer.V4.graphStageEquatorFactor_homologyMap_eq,
      `JainFirst.Floer.V4.graphStageDiscClass,
      `JainFirst.Floer.V4.graphStageDiscClass_eq,
      `JainFirst.Floer.V4.graphStageDiscClass_projection]),
    (`JainFirst.Floer.GraphStageDiscProjection, #[
      `JainFirst.Floer.V4.graphStageSingleEdge,
      `JainFirst.Floer.V4.graphStageEdgePair,
      `JainFirst.Floer.V4.graphStageEdgeDisc,
      `JainFirst.Floer.V4.graphStageEdgeHolomorphicDisc,
      `JainFirst.Floer.V4.graphStageEdgeDisc_relClass,
      `JainFirst.Floer.V4.graphStageEdgePair_degree,
      `JainFirst.Floer.V4.graphStageEdgeDisc_degree,
      `JainFirst.Floer.V4.graphStageEquatorDisc,
      `JainFirst.Floer.V4.graphStageEquatorDisc_relClass,
      `JainFirst.Floer.V4.graphStageEquatorDisc_degree]),
    (`JainFirst.Floer.GraphStageDiscGeometry, #[
      `JainFirst.Floer.V4.graphStageDegrees_of_mem,
      `JainFirst.Floer.V4.graphStageDegrees_of_notMem,
      `JainFirst.Floer.V4.graphStageDisc_area,
      `JainFirst.Floer.V4.graphStageEdgeDisc_area,
      `JainFirst.Floer.V4.graphStageDisc_degree_nonneg,
      `JainFirst.Floer.V4.graphStageEdgeDisc_not_nonconstant_of_degree_zero,
      `JainFirst.Floer.V4.graphStageDisc_coordinate_eq_of_degree_zero,
      `JainFirst.Floer.V4.graphStageDisc_unique_active_edge,
      `JainFirst.Floer.V4.graphStageDisc_area_eq_two_pi_iff,
      `JainFirst.Floer.V4.graphStageDisc_nonconstant_area_lower_bound]),
    (`JainFirst.Floer.GraphStageDiscSupport, #[
      `JainFirst.Floer.V4.graphStageDisc_reconstruct,
      `JainFirst.Floer.V4.graphStageDisc_relClass_reconstruct,
      `JainFirst.Floer.V4.graphStageDisc_degreeOne_active_hemisphere,
      `JainFirst.Floer.V4.graphStageDisc_degreeOne_support,
      `JainFirst.Floer.V4.graphStageDisc_areaTwoPi_normalForm])]
  unless owners.size == 4 do
    throwError "Graph stage disc audit must have exactly four implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate graph stage disc owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing graph stage disc implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Graph stage disc owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Graph stage disc owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty graph stage disc actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate graph stage disc required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported graph stage disc public head: {name}"
      if isPrivateName name then
        throwError m!"Graph stage disc required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Graph stage disc public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive graph stage disc axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"GRAPH_STAGE_DISC_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"GRAPH_STAGE_DISC_ORIGIN {summary.compress}"
  unless seenRequired.size == 34 do
    throwError "Graph stage disc audit must check exactly thirty-four explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"GRAPH_STAGE_DISC_SUMMARY {summary.compress}"
