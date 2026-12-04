module

public import JainFirst.Floer.GraphStageDiscFibre
public import JainFirst.Pairwise.GraphStageRoundPotential
import all JainFirst.Floer.GraphStageDiscFibre
import all JainFirst.Pairwise.GraphStageRoundPotential
import Lean

/-! Exhaustive actual-origin and exported-head audit of the complete original
graph-stage degree-one evaluation fibre and its native upper-boundary weighted
count. The actual coefficient-image brane is retained; the `discPotential`
consumer keeps a separately supplied Maslov function and explicit calibration.
Private and generated declarations are included, and only the standard three
recursive axioms are permitted. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Floer.GraphStageDiscFibre, #[
      `JainFirst.Floer.V4.GraphStageDegreeOneEvaluationFiber,
      `JainFirst.Floer.V4.graphStageDegreeOneFibreSection,
      `JainFirst.Floer.V4.graphStageDegreeOneFibreSection_injective,
      `JainFirst.Floer.V4.graphStageDegreeOneFibreSection_surjective,
      `JainFirst.Floer.V4.graphStageDegreeOneFibreEquiv,
      `JainFirst.Floer.V4.graphStageDegreeOneFibreEquiv_class,
      `JainFirst.Floer.V4.graphStageDegreeOneFibre_card,
      `JainFirst.Floer.V4.graphStageMaslovTwoFibreEquiv_of_calibration]),
    (`JainFirst.Pairwise.GraphStageRoundPotential, #[
      `JainFirst.Pairwise.GraphCoefficients.unitBranes_stage_weight,
      `JainFirst.Pairwise.GraphCoefficients.graphStageRoundWeightedCount,
      `JainFirst.Pairwise.GraphCoefficients.graphStageRoundWeightedCount_eq_class_sum,
      `JainFirst.Pairwise.GraphCoefficients.graphStageRoundWeightedCount_eq_sum,
      `JainFirst.Pairwise.GraphCoefficients.graphStageRoundWeightedCount_independent,
      `JainFirst.Pairwise.GraphCoefficients.graphStageRoundWeightedCount_eq_zero,
      `JainFirst.Pairwise.GraphCoefficients.graphStageRoundWeightedCount_generic_eq_zero,
      `JainFirst.Pairwise.GraphCoefficients.graphStageRoundDiscPotential,
      `JainFirst.Pairwise.GraphCoefficients.graphStageRoundDiscPotential_eq_count,
      `JainFirst.Pairwise.GraphCoefficients.graphStageRoundDiscPotential_eq_zero,
      `JainFirst.Pairwise.GraphCoefficients.graphStageRoundDiscPotential_generic_eq_zero])]
  unless owners.size == 2 do
    throwError "Graph stage round potential audit must have exactly two implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate graph stage round potential owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing graph stage round potential implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Graph stage round potential owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Graph stage round potential owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty graph stage round potential actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate graph stage round potential required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported graph stage round potential public head: {name}"
      if isPrivateName name then
        throwError m!"Graph stage round potential required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Graph stage round potential public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive graph stage round potential axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"GRAPH_STAGE_ROUND_POTENTIAL_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"GRAPH_STAGE_ROUND_POTENTIAL_ORIGIN {summary.compress}"
  unless seenRequired.size == 19 do
    throwError "Graph stage round potential audit must check exactly nineteen explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"GRAPH_STAGE_ROUND_POTENTIAL_SUMMARY {summary.compress}"
