module

public import JainFirst.Pairwise.GraphVertexRoundWeights
public import JainFirst.Pairwise.GraphVertexRoundPotential
public import JainFirst.Pairwise.GraphVertexRoundDiscPotential
import all JainFirst.Pairwise.GraphVertexRoundWeights
import all JainFirst.Pairwise.GraphVertexRoundPotential
import all JainFirst.Pairwise.GraphVertexRoundDiscPotential
import Lean

/-! Exhaustive actual-origin and exported-head audit of native graph vertex weights,
the complete original round evaluation-fibre sum, and its actual coefficient-image
`BackgroundBrane`/`discPotential` consumer. Private and generated declarations are
included. Only the standard three recursive axioms are permitted. Native determinant
Maslov calibration and selected-family boundary attachment remain separate. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.GraphVertexRoundWeights, #[
      `JainFirst.Pairwise.GraphCoefficients.stageExponent_vertexDisc,
      `JainFirst.Pairwise.GraphCoefficients.stageVertexDiscUnitWeight,
      `JainFirst.Pairwise.GraphCoefficients.stageVertexDiscUnitWeight_eq_vertexDegrees,
      `JainFirst.Pairwise.GraphCoefficients.stageVertexDiscUnitWeight_stage_independent,
      `JainFirst.Pairwise.GraphCoefficients.stageVertexDiscUnitWeight_eq_product,
      `JainFirst.Pairwise.GraphCoefficients.stageVertexDiscUnitWeight_inserted,
      `JainFirst.Pairwise.GraphCoefficients.stageVertexDiscUnitWeight_diagonal]),
    (`JainFirst.Pairwise.GraphVertexRoundPotential, #[
      `JainFirst.Pairwise.GraphCoefficients.graphVertexRoundWeightedCount,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexRoundWeightedCount_eq_class_sum,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexRoundWeightedCount_eq_sum,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexRoundWeightedCount_independent,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexRoundWeightedCount_eq_zero,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexRoundWeightedCount_generic_eq_zero]),
    (`JainFirst.Pairwise.GraphVertexRoundDiscPotential, #[
      `JainFirst.Pairwise.GraphCoefficients.degreeUnitCharacter,
      `JainFirst.Pairwise.GraphCoefficients.unitBackground,
      `JainFirst.Pairwise.GraphCoefficients.unitBranes,
      `JainFirst.Pairwise.GraphCoefficients.unitBranes_evaluate,
      `JainFirst.Pairwise.GraphCoefficients.unitBranes_vertex_weight,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexRoundDiscPotential,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexRoundDiscPotential_eq_count,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexRoundDiscPotential_eq_zero,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexRoundDiscPotential_generic_eq_zero])]
  unless owners.size == 3 do
    throwError "Graph vertex round potential audit must have exactly three implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate graph vertex round potential owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing graph vertex round potential implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Graph vertex round potential owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Graph vertex round potential owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty graph vertex round potential actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate graph vertex round potential required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported graph vertex round potential public head: {name}"
      if isPrivateName name then
        throwError m!"Graph vertex round potential required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Graph vertex round potential public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive graph vertex round potential axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"GRAPH_VERTEX_ROUND_POTENTIAL_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"GRAPH_VERTEX_ROUND_POTENTIAL_ORIGIN {summary.compress}"
  unless seenRequired.size == 22 do
    throwError "Graph vertex round potential audit must check exactly twenty-two explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"GRAPH_VERTEX_ROUND_POTENTIAL_SUMMARY {summary.compress}"
