module

public import JainFirst.Floer.GraphStageDiscEnergy
public import JainFirst.Floer.GraphStageSphereArea
public import JainFirst.Floer.GraphStageDiscStableReduction
import all JainFirst.Floer.GraphStageDiscEnergy
import all JainFirst.Floer.GraphStageSphereArea
import all JainFirst.Floer.GraphStageDiscStableReduction
import Lean

/-! Exhaustive actual-origin and exported-head audit of physical graph-stage
energy gaps and reduction of the original one-marked stable disc tree. Private
and generated declarations are included, with only the standard recursive axioms.
The audited theorem does not construct a Gromov limit or a Fredholm chart. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Floer.GraphStageDiscEnergy, #[
      `JainFirst.Floer.V4.graphStageDisc_area_mem_two_pi,
      `JainFirst.Floer.V4.graphStageDisc_area_zero_of_not_nonconstant,
      `JainFirst.Floer.V4.graphStageDisc_two_pi_le_area_of_tame,
      `JainFirst.Floer.V4.graphStageDisc_area_zero_iff_of_tame,
      `JainFirst.Floer.V4.graphStageDisc_small_area_relClass_zero,
      `JainFirst.Floer.V4.graphStageDisc_univ_area,
      `JainFirst.Floer.V4.graphStageDisc_univ_four_pi_le_area_of_tame,
      `JainFirst.Floer.V4.graphStageDisc_univ_area_ne_two_pi_of_tame,
      `JainFirst.Floer.V4.graphStageDiscFamily_unique_nonconstant_at_two_pi]),
    (`JainFirst.Floer.GraphStageSphereArea, #[
      `JainFirst.Floer.V4.graphStageSphere_area_eq_absolute_relativeArea,
      `JainFirst.Floer.V4.graphStageSphere_area_mem_four_pi,
      `JainFirst.Floer.V4.graphStageSphere_four_pi_le_area_of_tame]),
    (`JainFirst.Floer.GraphStageDiscStableReduction, #[
      `JainFirst.Floer.V4.graphStageStable_no_sphere,
      `JainFirst.Floer.V4.graphStageStable_exists_disc_components,
      `JainFirst.Floer.V4.graphStageStable_nodes_eq_zero,
      `JainFirst.Floer.V4.graphStageStable_single_disc,
      `JainFirst.Floer.V4.graphStageStable_univ_energy_ne_two_pi_of_tame,
      `JainFirst.Floer.V4.graphStageStable_round_hemisphere_class,
      `JainFirst.Floer.V4.graphStageStable_round_normalForm])]
  unless owners.size == 3 do
    throwError "Graph stage stable audit must have exactly three implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate graph stage stable owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing graph stage stable implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Graph stage stable owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Graph stage stable owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty graph stage stable actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate graph stage stable required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported graph stage stable public head: {name}"
      if isPrivateName name then
        throwError m!"Graph stage stable required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Graph stage stable public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive graph stage stable axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"GRAPH_STAGE_STABLE_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"GRAPH_STAGE_STABLE_ORIGIN {summary.compress}"
  unless seenRequired.size == 19 do
    throwError "Graph stage stable audit must check exactly nineteen explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"GRAPH_STAGE_STABLE_SUMMARY {summary.compress}"
