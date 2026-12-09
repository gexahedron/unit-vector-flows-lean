module

public import JainFirst.Floer.GraphVertexDiscClass
public import JainFirst.Floer.GraphVertexDiscMarked
public import JainFirst.Floer.GraphVertexDiscEvaluation
import all JainFirst.Floer.GraphVertexDiscClass
import all JainFirst.Floer.GraphVertexDiscMarked
import all JainFirst.Floer.GraphVertexDiscEvaluation
import Lean

/-! Exhaustive actual-origin and exported-head audit of the actual graph vertex
disc class, continuous marked section and original quotient evaluation homeomorphisms.
Private and generated declarations are included. Only the standard three recursive
axioms are permitted. This audit does not assert native Sobolev endpoint acceptance. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Floer.GraphVertexDiscClass, #[
      `JainFirst.Graph.continuous_vertexBraneFactor_uncurry,
      `JainFirst.Graph.vertexBraneFactor_homologyMap_eq_of_path,
      `JainFirst.Graph.vertexBraneFactor_homologyMap_eq]),
    (`JainFirst.Floer.GraphVertexDiscMarked, #[
      `JainFirst.Floer.V4.graphVertexDiscClass,
      `JainFirst.Floer.V4.graphVertexDiscClass_eq,
      `JainFirst.Floer.V4.graphVertexDiscClass_maslov,
      `JainFirst.Floer.V4.continuous_graphVertexEvaluationPoint,
      `JainFirst.Floer.V4.graphVertexClassMarkedSection,
      `JainFirst.Floer.V4.graphVertexClassMarkedSection_map,
      `JainFirst.Floer.V4.graphVertexClassMarkedSection_mark,
      `JainFirst.Floer.V4.graphVertexClassMarkedSection_eval,
      `JainFirst.Floer.V4.continuous_graphVertexClassMarkedSection,
      `JainFirst.Floer.V4.graphVertexMarkedProjection,
      `JainFirst.Floer.V4.graphVertexMarked_inactive_constant,
      `JainFirst.Floer.V4.graphVertexMarked_reconstruct]),
    (`JainFirst.Floer.GraphVertexDiscEvaluation, #[
      `JainFirst.Floer.V4.graphVertexClassEvaluation_injective,
      `JainFirst.Floer.V4.graphVertexClassEvaluationHomeomorph,
      `JainFirst.Floer.V4.graphVertexClassEvaluationHomeomorph_apply,
      `JainFirst.Floer.V4.graphVertexClassEvaluationHomeomorph_symm_apply,
      `JainFirst.Floer.V4.graphVertexClassFibreUnique,
      `JainFirst.Floer.V4.graphVertexClassFibre_card,
      `JainFirst.Floer.V4.graphVertexMaslovTwoFibreEquiv,
      `JainFirst.Floer.V4.graphVertexMaslovTwoFibreEquiv_class,
      `JainFirst.Floer.V4.graphVertexMaslovTwoFibre_card])]
  unless owners.size == 3 do
    throwError "Graph vertex disc audit must have exactly three implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate graph vertex disc owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing graph vertex disc implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Graph vertex disc owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Graph vertex disc owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty graph vertex disc actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate graph vertex disc required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported graph vertex disc public head: {name}"
      if isPrivateName name then
        throwError m!"Graph vertex disc required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Graph vertex disc public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive graph vertex disc axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"GRAPH_VERTEX_DISC_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"GRAPH_VERTEX_DISC_ORIGIN {summary.compress}"
  unless seenRequired.size == 24 do
    throwError "Graph vertex disc audit must check exactly twenty-four explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"GRAPH_VERTEX_DISC_SUMMARY {summary.compress}"
