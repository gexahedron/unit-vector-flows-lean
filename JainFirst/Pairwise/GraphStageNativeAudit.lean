module

public import JainFirst.Pairwise.GraphStageNativeMaslov
public import JainFirst.Pairwise.GraphStageNativeFibre
public import JainFirst.Pairwise.GraphStageNativePotential
public import JainFirst.Pairwise.GraphStageNativeStableArea
public import JainFirst.Pairwise.GraphStageNativeStableReduction
import all JainFirst.Pairwise.GraphStageNativeMaslov
import all JainFirst.Pairwise.GraphStageNativeFibre
import all JainFirst.Pairwise.GraphStageNativePotential
import all JainFirst.Pairwise.GraphStageNativeStableArea
import all JainFirst.Pairwise.GraphStageNativeStableReduction
import Lean

/-! Exhaustive actual-origin, exported-head, and recursive standard-three-axiom audit
of the actual determinant stage-disc and original stable-tree attachments. All
private/generated declarations in the five implementation modules are included.
No selected perturbation family or analytic compactification is asserted. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.GraphStageNativeMaslov, #[
      `JainFirst.Pairwise.NativeGraphStage.maslov_two_iff_degree_one,
      `JainFirst.Pairwise.NativeGraphStage.relativeArea_eq_pi_mul_maslov,
      `JainFirst.Pairwise.NativeGraphStage.disc_area_eq_pi_mul_maslov,
      `JainFirst.Pairwise.NativeGraphStage.disc_maslov_two_iff_area_two_pi,
      `JainFirst.Pairwise.NativeGraphStage.hemisphere_maslov,
      `JainFirst.Pairwise.NativeGraphStage.univ_maslov_eq_four_mul,
      `JainFirst.Pairwise.NativeGraphStage.univ_maslov_ne_two,
      `JainFirst.Pairwise.NativeGraphStage.disc_maslov_nonneg,
      `JainFirst.Pairwise.NativeGraphStage.disc_maslov_zero_iff_constant,
      `JainFirst.Pairwise.NativeGraphStage.two_le_disc_maslov,
      `JainFirst.Pairwise.NativeGraphStage.disc_relClass_zero_of_maslov_lt_two,
      `JainFirst.Pairwise.NativeGraphStage.univ_four_le_disc_maslov,
      `JainFirst.Pairwise.NativeGraphStage.maslov_two_disc_class,
      `JainFirst.Pairwise.NativeGraphStage.maslov_two_disc_normalForm]),
    (`JainFirst.Pairwise.GraphStageNativeFibre, #[
      `JainFirst.Pairwise.NativeGraphStage.maslovTwoFibreEquiv,
      `JainFirst.Pairwise.NativeGraphStage.maslovTwoFibre_finite,
      `JainFirst.Pairwise.NativeGraphStage.maslovTwoFibreEquiv_class,
      `JainFirst.Pairwise.NativeGraphStage.maslovTwoFibre_card,
      `JainFirst.Pairwise.NativeGraphStage.inactiveDartEquiv,
      `JainFirst.Pairwise.NativeGraphStage.maslovTwoFibre_card_edges,
      `JainFirst.Pairwise.NativeGraphStage.maslovTwoFibre_nonempty_iff,
      `JainFirst.Pairwise.NativeGraphStage.maslovTwoClass_has_disc_iff,
      `JainFirst.Pairwise.NativeGraphStage.maslovTwoClass_evaluation_homeomorph,
      `JainFirst.Pairwise.NativeGraphStage.maslovTwoClass_fibre_card]),
    (`JainFirst.Pairwise.GraphStageNativePotential, #[
      `JainFirst.Pairwise.NativeGraphStage.maslovTwoFibre_weight,
      `JainFirst.Pairwise.NativeGraphStage.discPotential_eq_count,
      `JainFirst.Pairwise.NativeGraphStage.discPotential_eq_sum,
      `JainFirst.Pairwise.NativeGraphStage.discPotential_independent,
      `JainFirst.Pairwise.NativeGraphStage.discPotential_eq_zero,
      `JainFirst.Pairwise.NativeGraphStage.discPotential_generic_eq_zero,
      `JainFirst.Pairwise.NativeGraphStage.univ_maslovTwoFibre_isEmpty,
      `JainFirst.Pairwise.NativeGraphStage.univ_discPotential_eq_zero]),
    (`JainFirst.Pairwise.GraphStageNativeStableArea, #[
      `JainFirst.Pairwise.NativeGraphStage.sphere_area_eq_relativeArea,
      `JainFirst.Pairwise.NativeGraphStage.component_area_eq_relativeArea,
      `JainFirst.Pairwise.NativeGraphStage.tree_energy_eq_relativeArea,
      `JainFirst.Pairwise.NativeGraphStage.tree_energy_eq_pi_mul_maslov,
      `JainFirst.Pairwise.NativeGraphStage.tree_maslov_two_iff_energy_two_pi]),
    (`JainFirst.Pairwise.GraphStageNativeStableReduction, #[
      `JainFirst.Pairwise.NativeGraphStage.stable_maslov_le_two_no_sphere,
      `JainFirst.Pairwise.NativeGraphStage.stable_maslov_two_nodes_zero,
      `JainFirst.Pairwise.NativeGraphStage.stable_maslov_two_single_disc,
      `JainFirst.Pairwise.NativeGraphStage.stable_maslov_two_marked_representative,
      `JainFirst.Pairwise.NativeGraphStage.stable_maslov_two_original_fibre,
      `JainFirst.Pairwise.NativeGraphStage.stable_maslov_two_round_class,
      `JainFirst.Pairwise.NativeGraphStage.stable_maslov_two_round_normalForm])]
  unless owners.size == 5 do
    throwError "Graph stage native attachment audit must have exactly five implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate graph stage native attachment owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing graph stage native attachment implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Graph stage native attachment owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Graph stage native attachment owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty graph stage native attachment actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate graph stage native attachment required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported graph stage native attachment public head: {name}"
      if isPrivateName name then
        throwError m!"Graph stage native attachment required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Graph stage native attachment public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive graph stage native attachment axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"GRAPH_STAGE_NATIVE_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"GRAPH_STAGE_NATIVE_ORIGIN {summary.compress}"
  unless seenRequired.size == 44 do
    throwError "Graph stage native attachment audit must check exactly 44 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"GRAPH_STAGE_NATIVE_SUMMARY {summary.compress}"
