module

public import JainFirst.Unconditional.DiscPhysicalNormalization.PhysicalPullback
import all JainFirst.Unconditional.DiscPhysicalNormalization.PhysicalPullback
public import JainFirst.Unconditional.DiscPhysicalNormalization.KernelContinuity
import all JainFirst.Unconditional.DiscPhysicalNormalization.KernelContinuity
public import JainFirst.Unconditional.DiscPhysicalNormalization.DiscCentre
import all JainFirst.Unconditional.DiscPhysicalNormalization.DiscCentre
public import JainFirst.Unconditional.DiscPhysicalNormalization.ActualClocks
import all JainFirst.Unconditional.DiscPhysicalNormalization.ActualClocks
public import JainFirst.Unconditional.DiscPhysicalNormalization.ClockGram
import all JainFirst.Unconditional.DiscPhysicalNormalization.ClockGram
public import JainFirst.Unconditional.DiscPhysicalNormalization.CompactFieldLift
import all JainFirst.Unconditional.DiscPhysicalNormalization.CompactFieldLift
public import JainFirst.Unconditional.DiscPhysicalNormalization.ClockContinuity
import all JainFirst.Unconditional.DiscPhysicalNormalization.ClockContinuity
public import JainFirst.Unconditional.DiscPhysicalNormalization.ActualClockTangents
import all JainFirst.Unconditional.DiscPhysicalNormalization.ActualClockTangents
public import JainFirst.Unconditional.DiscPhysicalNormalization.ClockCutoff
import all JainFirst.Unconditional.DiscPhysicalNormalization.ClockCutoff
public import JainFirst.Unconditional.DiscPhysicalNormalization.ClockObservation
import all JainFirst.Unconditional.DiscPhysicalNormalization.ClockObservation
public import JainFirst.Unconditional.DiscPhysicalNormalization.ActualClockRank
import all JainFirst.Unconditional.DiscPhysicalNormalization.ActualClockRank
public import JainFirst.Unconditional.DiscPhysicalNormalization.MovingClockWindow
import all JainFirst.Unconditional.DiscPhysicalNormalization.MovingClockWindow
public import JainFirst.Unconditional.DiscPhysicalNormalization.OriginalDiscRegularCore
import all JainFirst.Unconditional.DiscPhysicalNormalization.OriginalDiscRegularCore
public import JainFirst.Unconditional.DiscPhysicalNormalization.OriginalClockRank
import all JainFirst.Unconditional.DiscPhysicalNormalization.OriginalClockRank
public import JainFirst.Unconditional.DiscPhysicalNormalization.NormalizedSlices
import all JainFirst.Unconditional.DiscPhysicalNormalization.NormalizedSlices
public import JainFirst.Unconditional.DiscPhysicalNormalization.Main
import all JainFirst.Unconditional.DiscPhysicalNormalization.Main
import Lean

/-!
# Exhaustive origin and recursive-axiom audit of physical disc normalization

Enumerate every declaration actually originating in the implementation,
including private and generated declarations. Check every required public
head's origin, visibility and kind. Recursive axioms are restricted to
`propext`, `Classical.choice` and `Quot.sound`.

The audit is compiler evidence. Independent review of the unchanged original
physical-normalization contract and of the exact source provenance remains
necessary before accepting the action.
-/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let scopes : Array (Name × Array (Name × String)) := #[
    (`JainFirst.Unconditional.DiscPhysicalNormalization.PhysicalPullback, #[
      (`JainFirst.Unconditional.DiscPhysicalNormalization.IsPhysicalCoordinate, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.physicalDomain, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.physicalCoordinate, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.physicalCoordinate_spec, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.physicalCoordinate_unique, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.physicalPhase, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.physicalCoordinate_dist_le, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.physicalPhase_continuous, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.measuredMap_isPhysicalCoordinate, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.measuredMap_mem_physicalDomain, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.pullback, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.physicalPhase_map, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.pullback_isClosed_ker, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.mem_pullback_ker_iff_physicalPhase_zero, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.continuous_pullback_source, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.continuous_varying_pullback_source, "theorem")]),
    (`JainFirst.Unconditional.DiscPhysicalNormalization.KernelContinuity, #[
      (`JainFirst.Unconditional.DiscPhysicalNormalization.kernelProjection_range, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.continuous_kernelProjection, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.exists_local_kernelProjection, "theorem")]),
    (`JainFirst.Unconditional.DiscPhysicalNormalization.DiscCentre, #[
      (`JainFirst.Unconditional.DiscPhysicalNormalization.trineFibreDisc_nonconstant, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.exists_trineFibreDisc_immersed_point, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.OriginalDiscCentre, "inductive"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.originalDiscCentre, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.originalDiscCentre_mem_open, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.originalDiscCentre_injective, "theorem")]),
    (`JainFirst.Unconditional.DiscPhysicalNormalization.ActualClocks, #[
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockDomain, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.isOpen_discClockDomain, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockDirection, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockReference, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockFormula_eq_actual, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockFeatures, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockFeatures_eq_joint, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.contDiffOn_discClockFeatures, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockFeatures_eq_actual, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockAmbientCentre, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.contDiffOn_discClockAmbientCentre, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockAmbientCentre_eq_actual, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockFeatures_mem_residualDomain, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockRead, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.contDiffOn_discClockRead, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockRead_leftInverse, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockField, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.contDiffOn_discClockField, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockAmbientCentre_hasFDerivAt_parameters, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockAmbient_tube_eq, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClock_fibreDerivative_eq_actual, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockRead_actual_leftInverse, "theorem")]),
    (`JainFirst.Unconditional.DiscPhysicalNormalization.ClockGram, #[
      (`JainFirst.Unconditional.DiscPhysicalNormalization.CompactClockField, "inductive"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.CompactClockField.eq_zero_of_not_mem, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.CompactClockField.dual, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.CompactClockField.dual_apply, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.physicalBoundedExtension, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.physicalBoundedExtension_apply, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.clockMoment, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.clockMoment_apply, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.clockObservation, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.clockObservation_apply, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.clockCombination, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.clockCombination_continuous, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.clockCombination_compact, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.clockGram_identity, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.clockGram_positive, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.clockObservation_surjective_of_lifts, "theorem")]),
    (`JainFirst.Unconditional.DiscPhysicalNormalization.CompactFieldLift, #[
      (`JainFirst.Unconditional.DiscPhysicalNormalization.compact_interior_field_trace, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.exists_measured_compact_field, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.measuredCompactField, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.measuredCompactField_readback, "theorem")]),
    (`JainFirst.Unconditional.DiscPhysicalNormalization.ClockContinuity, #[
      (`JainFirst.Unconditional.DiscPhysicalNormalization.continuous_clockMoment, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.continuous_clockObservation, "theorem")]),
    (`JainFirst.Unconditional.DiscPhysicalNormalization.ActualClockTangents, #[
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockPhysicalCentre, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockPhysicalCentre_eq_actual, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.contMDiffOn_discClockPhysicalCentre, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockAmbientDerivative_eq_physical, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockAmbientOperator, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockOperator, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.contDiffOn_discClockOperator, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockOperator_apply, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockPhysicalCentre_eq_tube, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockVertical_eq_native_frame, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockAmbientDerivative_mem_actual_range, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockRead_reconstruct_actual_derivative, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockOperator_injective_of_ambient, "theorem")]),
    (`JainFirst.Unconditional.DiscPhysicalNormalization.ClockCutoff, #[
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockCore, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.isOpen_discClockCore, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockCore_nonempty, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.DiscClockCutoff, "inductive"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.nonempty_discClockCutoff, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockCutoff, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.DiscClockCutoff.tsupport_core, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.DiscClockCutoff.tsupport_interior, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.DiscClockCutoff.innerBall_nonempty, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.DiscClockCutoff.innerBall_core, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.DiscClockCutoff.one_on_innerBall, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.localizedDiscClock, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.localizedDiscClock_tsupport, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.localizedDiscClock_compact, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.localizedDiscClock_interior, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.localizedDiscClock_smooth, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.compactDiscClock, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.localizedDiscClock_eq_actual, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.continuous_localizedDiscClock, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockHilbertEmbedding, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockHilbertEmbedding_injective, "theorem")]),
    (`JainFirst.Unconditional.DiscPhysicalNormalization.ClockObservation, #[
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discPhysicalObservation, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.continuous_discPhysicalObservation, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.trineObservation, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.trineNormalization, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.trineNormalizationKernel, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.trineNormalizationKernel_closed, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.trinePhysicalNormalization, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.trinePhysicalNormalization_pullback, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.trineNormalizationKernel_iff_physical_zero, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.continuous_trineNormalization, "theorem")]),
    (`JainFirst.Unconditional.DiscPhysicalNormalization.ActualClockRank, #[
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockAmbientOperator_injective_at_regular_core, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockOperator_injective_at_regular_core, "theorem")]),
    (`JainFirst.Unconditional.DiscPhysicalNormalization.MovingClockWindow, #[
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockWindowScale, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockWindowScale_pos, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockWindowScale_le_one, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.continuous_discClockWindowScale, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockDilation, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.sideCoordinate_discClockDilation, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockDilation_mem_core, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockWindowBound, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockWindowBound_compact, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.discClockCore_subset_windowBound, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.movingDiscCutoff, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.movingDiscCutoff_smooth, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.movingDiscCutoff_compact, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.movingDiscCutoff_core, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.movingDiscCutoff_interior, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.movingDiscWindow, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.movingDiscWindow_open, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.movingDiscWindow_nonempty, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.movingDiscWindow_core, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.movingDiscCutoff_one, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.continuous_discClockWindowInverse, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.continuous_movingDiscCutoff, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.movingDiscClock, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.movingDiscClock_tsupport, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.movingDiscClock_compact, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.movingDiscClock_interior, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.movingDiscClock_uniformSupport, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.movingDiscClock_smooth, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.movingCompactDiscClock, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.movingDiscClock_eq_actual, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.continuous_movingDiscClock, "theorem")]),
    (`JainFirst.Unconditional.DiscPhysicalNormalization.OriginalDiscRegularCore, #[
      (`JainFirst.Unconditional.DiscPhysicalNormalization.rescaledPoint_sideCoordinate_div, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.continuous_rescaledPoint, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.exists_trineFibreDisc_immersed_in_core, "theorem")]),
    (`JainFirst.Unconditional.DiscPhysicalNormalization.OriginalClockRank, #[
      (`JainFirst.Unconditional.DiscPhysicalNormalization.exists_discClockOperator_injective_mem_open_core, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.exists_discClockFields_independent_mem_open_core, "theorem")]),
    (`JainFirst.Unconditional.DiscPhysicalNormalization.NormalizedSlices, #[
      (`JainFirst.Unconditional.DiscPhysicalNormalization.trineClockCombination_independent, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.trineNormalization_surjective, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.trineTransportedNormalization, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.continuous_trineTransportedNormalization, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.TrineNormalizationKernelsContinuous, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.trineNormalization_kernels_continuous, "theorem")]),
    (`JainFirst.Unconditional.DiscPhysicalNormalization.Main, #[
      (`JainFirst.Unconditional.DiscPhysicalNormalization.original_disc_physical_normalizations, "theorem")])]
  unless scopes.size == 16 do
    throwError "Physical disc normalization must audit exactly 16 implementation origins"
  let kindOf : ConstantInfo → String := fun info ↦
    match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let owners := scopes.map Prod.fst
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.DiscPhysicalNormalization." then
      unless owners.contains imp.module do
        throwError m!"Imported physical normalization source missing from origin inventory: {imp.module}"
  let mut observedAxioms : Array Name := #[]
  let mut checkedOwners : Array Name := #[]
  let mut checkedPublic : Array Name := #[]
  let mut declarationCount := 0
  let mut privateCount := 0
  for (owner, required) in scopes do
    if checkedOwners.contains owner then
      throwError m!"Repeated physical normalization origin: {owner}"
    checkedOwners := checkedOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing physical normalization implementation origin: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Physical normalization origin must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Physical normalization origin must be a direct import-all: {owner}"
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Empty physical normalization actual-origin inventory: {owner}"
    let requiredNames := required.map Prod.fst
    for (name, expectedKind) in required do
      if checkedPublic.contains name then
        throwError m!"Repeated physical normalization required public head: {name}"
      checkedPublic := checkedPublic.push name
      unless fullEnv.contains name && publicEnv.contains name do
        throwError m!"Missing or non-exported physical normalization public head: {name}"
      if isPrivateName name then
        throwError m!"Required physical normalization head is private: {name}"
      unless names.contains name do
        throwError m!"Required physical normalization head has the wrong actual owner: {name}"
      let some info := fullEnv.find? name
        | throwError m!"Missing physical normalization declaration info: {name}"
      unless kindOf info == expectedKind do
        throwError m!"Wrong declaration kind for {name}: expected {expectedKind}, got {kindOf info}"
    for name in names do
      let some info := fullEnv.find? name
        | throwError m!"Missing originating physical normalization declaration info: {name}"
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive physical normalization axiom in {name}: {axiomName}"
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("private", toJson (isPrivateName name)),
        ("required_public", toJson (requiredNames.contains name)),
        ("kind", toJson (kindOf info)),
        ("axioms", toJson (axioms.map Name.toString))]
      logInfo m!"DISC_PHYSICAL_NORMALIZATION_AXIOMS {row.compress}"
    let originPrivate := (names.filter isPrivateName).size
    declarationCount := declarationCount + names.size
    privateCount := privateCount + originPrivate
    let originSummary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson originPrivate),
      ("required_public", toJson required.size)]
    logInfo m!"DISC_PHYSICAL_NORMALIZATION_ORIGIN {originSummary.compress}"
  unless checkedPublic.size == 158 do
    throwError "Physical disc normalization must audit exactly 158 required public heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"DISC_PHYSICAL_NORMALIZATION_SUMMARY {summary.compress}"
