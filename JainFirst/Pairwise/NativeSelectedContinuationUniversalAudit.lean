module

public import JainFirst.Pairwise.NativeSelectedContinuationUniversal
public import JainFirst.Pairwise.NativeSelectedContinuationUniversalDirections
public import JainFirst.Pairwise.NativeSelectedContinuationUniversalGeometry
public import JainFirst.Pairwise.NativeSelectedContinuationUniversalParameters
public import JainFirst.Pairwise.NativeSelectedContinuationUniversalReadout
public import JainFirst.Pairwise.NativeSelectedContinuationUniversalActual
public import JainFirst.Pairwise.NativeSelectedContinuationUniversalTargets
public import JainFirst.Pairwise.NativeSelectedContinuationUniversalTests
import all JainFirst.Pairwise.NativeSelectedContinuationUniversal
import all JainFirst.Pairwise.NativeSelectedContinuationUniversalDirections
import all JainFirst.Pairwise.NativeSelectedContinuationUniversalGeometry
import all JainFirst.Pairwise.NativeSelectedContinuationUniversalParameters
import all JainFirst.Pairwise.NativeSelectedContinuationUniversalReadout
import all JainFirst.Pairwise.NativeSelectedContinuationUniversalActual
import all JainFirst.Pairwise.NativeSelectedContinuationUniversalTargets
import all JainFirst.Pairwise.NativeSelectedContinuationUniversalTests
import Lean

/-!
# Exhaustive origin and recursive axiom audit for continuation universal surjectivity

Every originating declaration, including private and generated declarations,
is checked. Required public heads must retain their exact origin, visibility
and declaration kind. Only the standard three Lean axioms are permitted.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array (Name × Array (Name × Bool)) := #[
    (`JainFirst.Pairwise.NativeSelectedContinuationUniversal, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationUniversal.surjective_nativeContinuation_derivative, true),
      (`JainFirst.Pairwise.NativeSelectedContinuationUniversal.surjective_nativeContinuation_fderiv, true)]),
    (`JainFirst.Pairwise.NativeSelectedContinuationUniversalDirections, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationUniversal.exists_HamiltonianDirection_mem_closure_range, true)]),
    (`JainFirst.Pairwise.NativeSelectedContinuationUniversalGeometry, #[
      (`JainFirst.NativeInterface.V2.SpatialStripTube.continuationInteriorRegion, false),
      (`JainFirst.NativeInterface.V2.SpatialStripTube.isOpen_continuationInteriorRegion, true),
      (`JainFirst.NativeInterface.V2.SpatialStripTube.continuationAmbientTube, false),
      (`JainFirst.NativeInterface.V2.SpatialStripTube.continuationAmbientVertical, false),
      (`JainFirst.NativeInterface.V2.SpatialStripTube.continuationAmbientHorizontal, false),
      (`JainFirst.NativeInterface.V2.SpatialStripTube.continuationAmbientReadback, false),
      (`JainFirst.NativeInterface.V2.SpatialStripTube.contDiffOn_continuationAmbientTube, true),
      (`JainFirst.NativeInterface.V2.SpatialStripTube.contDiffOn_continuationAmbientVertical, true),
      (`JainFirst.NativeInterface.V2.SpatialStripTube.contDiffOn_continuationAmbientHorizontal, true),
      (`JainFirst.NativeInterface.V2.SpatialStripTube.continuationAmbientVertical_apply, true),
      (`JainFirst.NativeInterface.V2.SpatialStripTube.continuationAmbientHorizontal_apply, true),
      (`JainFirst.NativeInterface.V2.SpatialStripTube.injective_continuationAmbientVertical, true),
      (`JainFirst.NativeInterface.V2.SpatialStripTube.contDiffOn_continuationAmbientReadback, true),
      (`JainFirst.NativeInterface.V2.SpatialStripTube.continuationAmbientReadback_apply, true),
      (`JainFirst.NativeInterface.V2.SpatialStripTube.continuationPrincipalInFrame_square, true),
      (`JainFirst.NativeInterface.V2.SpatialStripTube.contDiffOn_continuationCoefficients, true),
      (`JainFirst.NativeInterface.V2.SpatialStripTube.continuousOn_frame_zero_complex, true)]),
    (`JainFirst.Pairwise.NativeSelectedContinuationUniversalParameters, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationUniversal.sourceCore_subset_nativeComplexStrip, true),
      (`JainFirst.Pairwise.NativeSelectedContinuationUniversal.framedHamiltonianParameterLinear, false),
      (`JainFirst.Pairwise.NativeSelectedContinuationUniversal.framedHamiltonianParameter, false),
      (`JainFirst.Pairwise.NativeSelectedContinuationUniversal.framedHamiltonianParameter_apply, true),
      (`JainFirst.Pairwise.NativeSelectedContinuationUniversal.framedResidual_hasFDerivAt, true),
      (`JainFirst.Pairwise.NativeSelectedContinuationUniversal.fderiv_framedResidual_apply, true),
      (`JainFirst.Pairwise.NativeSelectedContinuationUniversal.continuousOn_nativeContinuationWeight, true),
      (`JainFirst.Pairwise.NativeSelectedContinuationUniversal.nativeParameter_readout, true)]),
    (`JainFirst.Pairwise.NativeSelectedContinuationUniversalReadout, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationUniversal.nativeState_readout_of_coefficients, true),
      (`JainFirst.Pairwise.NativeSelectedContinuationUniversal.nativeParameter_readout_of_coefficients, true)]),
    (`JainFirst.Pairwise.NativeSelectedContinuationUniversalActual, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationUniversal.FixedPairUniversalWitness, false),
      (`JainFirst.Pairwise.NativeSelectedContinuationUniversal.fixedPairUniversalWitness_of_fredholm, true),
      (`JainFirst.Pairwise.NativeSelectedContinuationUniversal.exists_retainedOrdinaryFixedPairUniversal, true),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_baseline_nativeContinuation_universal, true),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selected_nativeContinuation_universal_of_originalPacketWeight, true)]),
    (`JainFirst.Pairwise.NativeSelectedContinuationUniversalTargets, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationUniversal.surjective_fixedSphereProduct_nativeContinuation_derivative, true),
      (`JainFirst.Pairwise.NativeSelectedContinuationUniversal.surjective_fixedSphereProduct_nativeContinuation_fderiv, true),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.surjective_selected_nativeContinuation_derivative, true),
      (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.surjective_selected_nativeContinuation_fderiv, true)]),
    (`JainFirst.Pairwise.NativeSelectedContinuationUniversalTests, #[
      (`JainFirst.Pairwise.NativeSelectedContinuationUniversal.nativeComplex_readout, true),
      (`JainFirst.Pairwise.NativeSelectedContinuationUniversal.surjective_coprod_of_complexTarget, true),
      (`JainFirst.Pairwise.NativeSelectedContinuationUniversal.nativeContinuationState_interiorTest, true)])]
  unless owners.size == 8 do
    throwError "Unexpected continuation universal-surjectivity origin count"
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
    for (name, isTheorem) in required do
      if seenRequired.contains name then
        throwError m!"Duplicate required public head: {name}"
      seenRequired := seenRequired.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported required public head: {name}"
      if isPrivateName name then
        throwError m!"Required public head is private: {name}"
      unless names.contains name do
        throwError m!"Required public head has the wrong actual origin: {name}"
      match fullEnv.find? name with
      | some (.thmInfo _) =>
          unless isTheorem do throwError m!"Definition became a theorem: {name}"
      | some (.defnInfo _) =>
          if isTheorem then throwError m!"Theorem became a definition: {name}"
      | _ => throwError m!"Unexpected declaration kind for required head: {name}"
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
      logInfo m!"NATIVE_CONTINUATION_UNIVERSAL_AXIOMS {row.compress}"
    let countPrivate := (names.filter isPrivateName).size
    total := total + names.size
    privateCount := privateCount + countPrivate
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson countPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"NATIVE_CONTINUATION_UNIVERSAL_ORIGIN {summary.compress}"
  unless seenRequired.size == 42 do
    throwError "Unexpected required public-head count"
  let summary := Json.mkObj [
    ("origins", toJson owners.size),
    ("declarations", toJson total),
    ("private", toJson privateCount),
    ("required_public", toJson seenRequired.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"NATIVE_CONTINUATION_UNIVERSAL_SUMMARY {summary.compress}"
