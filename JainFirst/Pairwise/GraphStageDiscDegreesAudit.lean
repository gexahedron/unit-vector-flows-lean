module

public import JainFirst.Pairwise.GraphStageDiscDegrees
import all JainFirst.Pairwise.GraphStageDiscDegrees
import Lean

/-! Exhaustive actual-origin and exported-head audit of native graph-stage hemisphere
class projections, full-class distinctness, singleton native degrees and the literal
upper-boundary coefficient. Private and generated declarations are included. Only
the standard three recursive axioms are permitted. This does not identify native
determinant Maslov with the total native degree. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.GraphStageDiscDegrees, #[
      `JainFirst.Pairwise.GraphCoefficients.graphStageDiscClass_projection_other,
      `JainFirst.Pairwise.GraphCoefficients.graphStageDiscClass_diagonalDegree,
      `JainFirst.Pairwise.GraphCoefficients.graphStageDiscClass_poleDegree,
      `JainFirst.Pairwise.GraphCoefficients.graphStageDiscClass_eq_iff,
      `JainFirst.Pairwise.GraphCoefficients.graphStageDiscClass_stageDegrees,
      `JainFirst.Pairwise.GraphCoefficients.graphStageDiscClass_sum_stageDegrees,
      `JainFirst.Pairwise.GraphCoefficients.stageExponent_stageDisc,
      `JainFirst.Pairwise.GraphCoefficients.stageUpperDiscUnitWeight,
      `JainFirst.Pairwise.GraphCoefficients.stageUpperDiscUnitWeight_eq_stageDegrees,
      `JainFirst.Pairwise.GraphCoefficients.stageUpperDiscUnitWeight_hemisphere])]
  unless owners.size == 1 do
    throwError "Graph stage disc degrees audit must have exactly one implementation owner"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate graph stage disc degrees owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing graph stage disc degrees implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Graph stage disc degrees owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Graph stage disc degrees owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty graph stage disc degrees actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate graph stage disc degrees required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported graph stage disc degrees public head: {name}"
      if isPrivateName name then
        throwError m!"Graph stage disc degrees required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Graph stage disc degrees public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive graph stage disc degrees axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"GRAPH_STAGE_DISC_DEGREES_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"GRAPH_STAGE_DISC_DEGREES_ORIGIN {summary.compress}"
  unless seenRequired.size == 10 do
    throwError "Graph stage disc degrees audit must check exactly ten explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"GRAPH_STAGE_DISC_DEGREES_SUMMARY {summary.compress}"
