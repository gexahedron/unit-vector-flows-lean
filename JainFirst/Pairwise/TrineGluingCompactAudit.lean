module

public import JainFirst.Analysis.AtTopFamilyUniform
public import JainFirst.Floer.NativeStripC0Gradient
public import JainFirst.Floer.NativeStripC0GradientBlowup
public import JainFirst.Floer.NativeStripC0GradientBoundary
public import JainFirst.Floer.NativeStripC0GradientCompact
public import JainFirst.Floer.NativeStripC0GradientLimit
public import JainFirst.Floer.NativeStripC0GradientPlane
public import JainFirst.Floer.NativeStripC0GradientRescaling
public import JainFirst.Pairwise.TrineGluingCompactConvergence
public import JainFirst.Pairwise.TrineGluingCompactBroken
public import JainFirst.Pairwise.TrineGluingCompactNativeValues
public import JainFirst.Pairwise.TrineGluingCompactSmooth
public import JainFirst.Pairwise.TrineGluingCompactUniform
import all JainFirst.Analysis.AtTopFamilyUniform
import all JainFirst.Floer.NativeStripC0Gradient
import all JainFirst.Floer.NativeStripC0GradientBlowup
import all JainFirst.Floer.NativeStripC0GradientBoundary
import all JainFirst.Floer.NativeStripC0GradientCompact
import all JainFirst.Floer.NativeStripC0GradientLimit
import all JainFirst.Floer.NativeStripC0GradientPlane
import all JainFirst.Floer.NativeStripC0GradientRescaling
import all JainFirst.Pairwise.TrineGluingCompactConvergence
import all JainFirst.Pairwise.TrineGluingCompactBroken
import all JainFirst.Pairwise.TrineGluingCompactNativeValues
import all JainFirst.Pairwise.TrineGluingCompactSmooth
import all JainFirst.Pairwise.TrineGluingCompactUniform
import Lean

/-!
# Exhaustive actual-origin audit of compact-window gluing convergence

Every implementation owner is imported publicly and with `import all`.
The audit enumerates all declarations whose actual module of origin is
one of the thirteen owners, including private and generated declarations.
It also verifies the exact ownership and exporting visibility of every
explicit public theorem head. Every recursive axiom must belong to
`propext`, `Classical.choice`, or `Quot.sound`.

Successful execution certifies this precise compiler environment. The
strict build evidence separately binds implementation sources, imports,
compiler and configuration hashes before and after the check. This audit
does not assert native recovery existence or a completed collar theorem.
-/

open Lean Elab Command

#print axioms JainFirst.Floer.V4.nativeStrip_compact_gradient_bound_of_locallyUniformly
#print axioms JainFirst.Pairwise.TrineAmbient.trineGluingCompact_smooth_convergence
#print axioms JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.eventually_shifted_recovered_jets
#print axioms JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.tendstoUniformlyOn_shifted_recovered_jets_filter
#print axioms JainFirst.Pairwise.TrineAmbient.TrineHeightIsolatedPairSplice.stripBrokenConverges_exact_recoveries

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array Name) := #[
    (`JainFirst.Analysis.AtTopFamilyUniform, #[
      `JainFirst.Analysis.eventually_forall_atTop_of_sequences]),
    (`JainFirst.Floer.NativeStripC0Gradient, #[
      `JainFirst.Floer.V4.nativeStrip_compact_gradient_bound_of_locallyUniformly]),
    (`JainFirst.Floer.NativeStripC0GradientBlowup, #[
      `JainFirst.StripCompactness.nativeC0_not_finite_boundary_normalization,
      `JainFirst.StripCompactness.nativeStrip_no_gradient_blowup_of_locallyUniformly]),
    (`JainFirst.Floer.NativeStripC0GradientBoundary, #[
      `JainFirst.StripCompactness.exists_nonconstant_native_halfPlane_of_normalized_derivatives]),
    (`JainFirst.Floer.NativeStripC0GradientCompact, #[
      `JainFirst.StripCompactness.nativeC0_compact_uniform_bound_of_no_diverging_diagonal]),
    (`JainFirst.Floer.NativeStripC0GradientLimit, #[
      `JainFirst.StripCompactness.nativeC0_tendsto_moving_source,
      `JainFirst.StripCompactness.nativeC0_rescaled_limit_eq_constant]),
    (`JainFirst.Floer.NativeStripC0GradientPlane, #[
      `JainFirst.StripCompactness.nativeC0_eventually_mapsTo_open_strip_of_distances,
      `JainFirst.StripCompactness.exists_nonconstant_native_plane_of_infinite_boundary_distances]),
    (`JainFirst.Floer.NativeStripC0GradientRescaling, #[
      `JainFirst.StripCompactness.exists_nonconstant_native_halfPlane_of_finite_boundary_distance]),
    (`JainFirst.Pairwise.TrineGluingCompactConvergence, #[
      `JainFirst.Pairwise.TrineAmbient.trineGluingCompact_smooth_convergence,
      `JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.tendstoUniformlyOn_shifted_recovered_jets]),
    (`JainFirst.Pairwise.TrineGluingCompactBroken, #[
      `JainFirst.Pairwise.TrineAmbient.TrineHeightIsolatedPairSplice.eventually_recovered_sequence_class_eq_add,
      `JainFirst.Pairwise.TrineAmbient.TrineHeightIsolatedPairSplice.eventually_recovered_sequence_energy_eq_add,
      `JainFirst.Pairwise.TrineAmbient.TrineHeightIsolatedPairSplice.tendsto_recovered_sequence_energy_add,
      `JainFirst.Pairwise.TrineAmbient.TrineHeightIsolatedPairSplice.stripBrokenConverges_exact_recoveries]),
    (`JainFirst.Pairwise.TrineGluingCompactNativeValues, #[
      `JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.tendstoLocallyUniformlyOn_shifted_recovered_strips]),
    (`JainFirst.Pairwise.TrineGluingCompactSmooth, #[
      `JainFirst.Pairwise.TrineAmbient.trineGluingCompact_straightened_convergence,
      `JainFirst.Pairwise.TrineAmbient.trineGluingCompact_smooth_complex_convergence_of_gradient,
      `JainFirst.Pairwise.TrineAmbient.trineGluingCompact_smooth_convergence_of_gradient]),
    (`JainFirst.Pairwise.TrineGluingCompactUniform, #[
      `JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.eventually_shifted_recovered_jets,
      `JainFirst.Pairwise.TrineAmbient.TrineHeightGluingInverseFamily.tendstoUniformlyOn_shifted_recovered_jets_filter])]
  unless owners.size == 13 do
    throwError "Compact gluing audit must have exactly thirteen implementation owners"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut seenOwners : Array Name := #[]
  let mut seenRequired : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  let mut total := 0
  let mut privateCount := 0
  for (owner, required) in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate compact gluing owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing compact gluing implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Compact gluing owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Compact gluing owner must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty compact gluing actual-origin inventory: {owner}"
    for name in required do
      if seenRequired.contains name then
        throwError m!"Duplicate compact gluing required-public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported compact gluing public head: {name}"
      if isPrivateName name then
        throwError m!"Compact gluing required-public head is private: {name}"
      unless names.contains name do
        throwError m!"Compact gluing public head has the wrong actual owner: {name}"
    for name in names do
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive compact gluing axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (required.contains name)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"TRINE_GLUING_COMPACT_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"TRINE_GLUING_COMPACT_ORIGIN {summary.compress}"
  unless seenRequired.size == 23 do
    throwError "Compact gluing audit must check exactly twenty-three explicit public theorem heads"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"TRINE_GLUING_COMPACT_SUMMARY {summary.compress}"
