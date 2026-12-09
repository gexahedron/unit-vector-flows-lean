module

public import JainFirst.Floer.GraphStageDiscMarked
public import JainFirst.Floer.GraphStageDiscEvaluation
import all JainFirst.Floer.GraphStageDiscMarked
import all JainFirst.Floer.GraphStageDiscEvaluation
import Lean

/-! Exhaustive actual-origin and exported-head audit of the actual graph-stage
marked hemisphere sections and original quotient evaluation homeomorphisms.
Private/generated declarations are included, and recursive axioms are restricted
to the standard three. No native Maslov calibration or Sobolev acceptance is asserted. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Floer.GraphStageDiscMarked, #[
      `JainFirst.Floer.V4.graphStageBoundaryPhase,
      `JainFirst.Floer.V4.continuous_graphStageBoundaryPhase,
      `JainFirst.Floer.V4.graphStageBoundaryPhase_eval,
      `JainFirst.Floer.V4.graphStageRoundStandardDisc,
      `JainFirst.Floer.V4.graphStageRoundStandardDisc_map,
      `JainFirst.Floer.V4.graphStageRoundStandardDisc_relClass,
      `JainFirst.Floer.V4.graphStageRoundStandardDisc_eval,
      `JainFirst.Floer.V4.graphStageClassMarkedSection,
      `JainFirst.Floer.V4.graphStageClassMarkedSection_mark,
      `JainFirst.Floer.V4.graphStageClassMarkedSection_eval,
      `JainFirst.Floer.V4.continuous_graphStageClassMarkedSection]),
    (`JainFirst.Floer.GraphStageDiscEvaluation, #[
      `JainFirst.Floer.V4.graphStageMarked_complement_constant,
      `JainFirst.Floer.V4.graphStageMarked_scalar_class,
      `JainFirst.Floer.V4.graphStageClassEvaluation_injective,
      `JainFirst.Floer.V4.graphStageClassEvaluationHomeomorph,
      `JainFirst.Floer.V4.graphStageClassEvaluationHomeomorph_apply,
      `JainFirst.Floer.V4.graphStageClassEvaluationHomeomorph_symm_apply,
      `JainFirst.Floer.V4.graphStageClassFibreUnique,
      `JainFirst.Floer.V4.graphStageClassFibre_card])]
  unless owners.size == 2 do
    throwError "Graph stage marked quotient audit must have exactly two implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate graph stage marked quotient owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing graph stage marked quotient implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Graph stage marked quotient owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Graph stage marked quotient owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty graph stage marked quotient actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate graph stage marked quotient required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported graph stage marked quotient public head: {name}"
      if isPrivateName name then
        throwError m!"Graph stage marked quotient required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Graph stage marked quotient public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive graph stage marked quotient axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"GRAPH_STAGE_MARKED_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"GRAPH_STAGE_MARKED_ORIGIN {summary.compress}"
  unless seenRequired.size == 19 do
    throwError "Graph stage marked quotient audit must check exactly 19 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"GRAPH_STAGE_MARKED_SUMMARY {summary.compress}"
