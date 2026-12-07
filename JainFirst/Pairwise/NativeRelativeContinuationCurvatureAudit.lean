module

public import JainFirst.Pairwise.NativeRelativeContinuationCurvatureTools
public import JainFirst.Pairwise.NativeRelativeContinuationCompactCurvature
public import JainFirst.Pairwise.NativeRelativeContinuationCompactCorrectionBound
public import JainFirst.Pairwise.NativeRelativeContinuationEndIntegralBound
public import JainFirst.Pairwise.NativeRelativeContinuationMovingCurvature
public import JainFirst.Pairwise.NativeRelativeContinuationMovingCorrectionBound
import all JainFirst.Pairwise.NativeRelativeContinuationCurvatureTools
import all JainFirst.Pairwise.NativeRelativeContinuationCompactCurvature
import all JainFirst.Pairwise.NativeRelativeContinuationCompactCorrectionBound
import all JainFirst.Pairwise.NativeRelativeContinuationEndIntegralBound
import all JainFirst.Pairwise.NativeRelativeContinuationMovingCurvature
import all JainFirst.Pairwise.NativeRelativeContinuationMovingCorrectionBound
import Lean

/-!
# Exhaustive origin and recursive axiom audit for all-neck correction bounds

Every declaration originating in the six implementation modules is audited,
including private and generated declarations. Required public statements
must be exported theorems with their exact originating module. Only the
standard three axioms are permitted anywhere in their proof dependencies.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Pairwise.NativeRelativeContinuationCurvatureTools, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationCurvature.hamiltonian_differentiable_source, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationCurvature.curvature_eq_longitudinal_deriv, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationCurvature.hasDerivAt_hamiltonian_length, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationCurvature.curvature_integrable_of_continuous_map, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationCurvature.integral_abs_curvature_translate, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationCurvature.integrable_curvature_translate, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationCurvature.curvature_perturbHamiltonian, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationCurvature.admissible_data_zero_curvature, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationCurvature.admissible_perturbation_curvature, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationCurvature.integrable_admissible_perturbation_curvature, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationCurvature.exists_admissible_perturbation_curvature_cost_bound, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationCompactCurvature, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationCurvature.curvature_eq_of_eventually_translated_hamiltonian, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationCurvature.compactRoundTrip_cylindricalEnds, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationCurvature.compactRoundTrip_curvature_majorized, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationCurvature.exists_compactRoundTrip_curvature_cost_bound, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationCompactCorrectionBound, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationCurvature.selectedCompactRelativeData_curvature_cost_bound, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationCurvature.selectedCompactRelativeData_cylindricalEnds, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationCurvature.selectedCompactRelativeData_exists_uniform_correction_bound, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationEndIntegralBound, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationCurvature.exists_uniform_endIntegral_bound, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationCurvature.exists_uniform_ordered_endIntegral_bound, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationCurvature.sphereProduct_exists_uniform_ordered_endIntegral_bound, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationMovingCurvature, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.data_curvature, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.abs_data_curvature_le, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.integrable_data_curvature, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.data_curvatureCost_le, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.norm_shiftedParameter_le, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.translatedData_cylindricalEnds, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.exists_translatedData_curvature_cost_bound, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.exists_translatedData_uniform_curvature_cost_on_ball, "theorem")]),
    (`JainFirst.Pairwise.NativeRelativeContinuationMovingCorrectionBound, #[
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.retained_continuationEndIntegral_eq_zero, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.exists_selected_translatedData_curvature_cost_bound, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.exists_selected_translatedData_analytic_correction_bound_on_ball, "theorem"),
      (`JainFirst.Pairwise.NativeRelativeContinuationMoving.exists_selected_family_analytic_correction_bound_on_ball, "theorem")])]
  unless owners.size == 6 do
    throwError "Unexpected correction-bound implementation origin count"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate implementation origin: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Origin is not a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Origin is not a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty actual-origin inventory: {owner}"
    for (name, requiredKind) in required do
      if seenRequired.contains name then
        throwError m!"Duplicate required public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported required public head: {name}"
      if isPrivateName name then
        throwError m!"Required public head is private: {name}"
      unless names.contains name do
        throwError m!"Required public head has the wrong actual origin: {name}"
      let actualKind ← match fullEnv.find? name with
        | some (.thmInfo _) => pure "theorem"
        | some (.defnInfo _) => pure "definition"
        | some (.inductInfo _) => pure "inductive"
        | _ => throwError m!"Unexpected declaration kind for required head: {name}"
      unless actualKind == requiredKind do
        throwError m!"Wrong declaration kind for {name}: {actualKind}, expected {requiredKind}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.any (fun r ↦ r.1 == name))),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"NATIVE_RELATIVE_CORRECTION_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"NATIVE_RELATIVE_CORRECTION_ORIGIN {summary.compress}"
  unless seenRequired.size == 33 do
    throwError "Unexpected required public-head count"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_RELATIVE_CORRECTION_SUMMARY {summary.compress}"
