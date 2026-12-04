module

public import JainFirst.Pairwise.GraphVertexNativeMaslov
public import JainFirst.Pairwise.GraphVertexNativePotential
public import JainFirst.Pairwise.GraphVertexNativeEnergy
public import JainFirst.Pairwise.GraphVertexNativeStableArea
public import JainFirst.Pairwise.GraphVertexNativeStableReduction
import all JainFirst.Pairwise.GraphVertexNativeMaslov
import all JainFirst.Pairwise.GraphVertexNativePotential
import all JainFirst.Pairwise.GraphVertexNativeEnergy
import all JainFirst.Pairwise.GraphVertexNativeStableArea
import all JainFirst.Pairwise.GraphVertexNativeStableReduction
import Lean

/-! Exhaustive actual-origin, exported-head, and recursive standard-three-axiom audit
of the actual determinant vertex-disc and original stable-tree attachments. All
private/generated declarations in the five implementation modules are included.
No selected perturbation family or analytic compactification is asserted. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Pairwise.GraphVertexNativeMaslov, #[
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNative_pairProjection,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexMaslov_eq_two_sum_degrees,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeMaslov_eq_vertexMaslov,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeMaslov_function_eq,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeMaslov_two_iff,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeMaslov_even,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeMaslov_diagonal,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeFibreToExisting,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeMaslovTwoFibreEquiv,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeMaslovTwoFibreEquiv_class,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeMaslovTwoFibre_finite,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeMaslovTwoFibre_card]),
    (`JainFirst.Pairwise.GraphVertexNativePotential, #[
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNative_discPotential_eq_class_sum,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeRoundDiscPotential,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeRoundDiscPotential_eq_class_sum,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeRoundDiscPotential_eq_count,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeRoundDiscPotential_eq_existing,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeRoundDiscPotential_eq_sum,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeRoundDiscPotential_independent,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeRoundDiscPotential_eq_zero,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeRoundDiscPotential_generic_eq_zero,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNative_discPotential_eq_zero,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNative_discPotential_generic_eq_zero]),
    (`JainFirst.Pairwise.GraphVertexNativeEnergy, #[
      `JainFirst.Pairwise.GraphCoefficients.graphVertexDisc_area,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexDisc_area_eq_pi_nativeMaslov,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexDisc_area_eq_two_pi_iff,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexDisc_area_mem_two_pi,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexDisc_area_zero_of_not_nonconstant,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexDisc_two_pi_le_area_of_tame,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeMaslov_nonneg_of_tame,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeMaslov_zero_iff_constant_of_tame,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeMaslov_two_le_of_nonconstant,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexDisc_small_area_relClass_zero,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexDiscFamily_unique_nonconstant_at_two_pi,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNative_round_class,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNative_round_single_factor,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeMaslovTwoClass_has_disc_iff,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeMaslovTwoClass_evaluation_homeomorph,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeMaslovTwoClass_fibre_card]),
    (`JainFirst.Pairwise.GraphVertexNativeStableArea, #[
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeArea_absolute_eq_stageArea,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeSphere_area_eq_relativeArea,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeComponent_area_eq_relativeArea,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeTree_energy_eq_relativeArea,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeTree_energy_eq_pi_maslov,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeTree_maslov_two_iff_energy_two_pi]),
    (`JainFirst.Pairwise.GraphVertexNativeStableReduction, #[
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeStable_no_sphere,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeStable_exists_disc_components,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeStable_nodes_eq_zero,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeStable_single_disc,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeStable_maslov_two_no_sphere,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeStable_maslov_two_nodes_eq_zero,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeStable_maslov_two_single_disc,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeStable_maslov_two_marked_representative,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeStable_maslov_two_original_fibre,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeStable_round_class,
      `JainFirst.Pairwise.GraphCoefficients.graphVertexNativeStable_round_single_factor])]
  unless owners.size == 5 do
    throwError "Graph vertex native attachment audit must have exactly five implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate graph vertex native attachment owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing graph vertex native attachment implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Graph vertex native attachment owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Graph vertex native attachment owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty graph vertex native attachment actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate graph vertex native attachment required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported graph vertex native attachment public head: {name}"
      if isPrivateName name then
        throwError m!"Graph vertex native attachment required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Graph vertex native attachment public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive graph vertex native attachment axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"GRAPH_VERTEX_NATIVE_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"GRAPH_VERTEX_NATIVE_ORIGIN {summary.compress}"
  unless seenRequired.size == 56 do
    throwError "Graph vertex native attachment audit must check exactly 56 explicit public heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"GRAPH_VERTEX_NATIVE_SUMMARY {summary.compress}"
