module

public import JainFirst.Unconditional.DiscPhysicalNormalization.PhysicalPullback
import all JainFirst.Unconditional.DiscPhysicalNormalization.PhysicalPullback
public import JainFirst.Unconditional.DiscPhysicalNormalization.KernelContinuity
import all JainFirst.Unconditional.DiscPhysicalNormalization.KernelContinuity
public import JainFirst.Unconditional.DiscPhysicalNormalization.InteriorEvaluation
import all JainFirst.Unconditional.DiscPhysicalNormalization.InteriorEvaluation
public import JainFirst.Unconditional.DiscPhysicalNormalization.DiscCentre
import all JainFirst.Unconditional.DiscPhysicalNormalization.DiscCentre
public import JainFirst.Unconditional.DiscPhysicalNormalization.MovingEvaluation
import all JainFirst.Unconditional.DiscPhysicalNormalization.MovingEvaluation
public import JainFirst.Unconditional.DiscPhysicalNormalization.ActualClocks
import all JainFirst.Unconditional.DiscPhysicalNormalization.ActualClocks
public import JainFirst.Unconditional.DiscPhysicalNormalization.ClockGram
import all JainFirst.Unconditional.DiscPhysicalNormalization.ClockGram
public import JainFirst.Unconditional.DiscPhysicalNormalization.CompactFieldLift
import all JainFirst.Unconditional.DiscPhysicalNormalization.CompactFieldLift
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
    (`JainFirst.Unconditional.DiscPhysicalNormalization.InteriorEvaluation, #[
      (`JainFirst.Unconditional.DiscPhysicalNormalization.physicalEvaluation, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.physicalEvaluation_apply, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.pointObservation, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.pointObservation_apply, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.physicalValue_interior_surjective, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.pointPullback_surjective, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.pointPullback_has_rightInverse, "theorem")]),
    (`JainFirst.Unconditional.DiscPhysicalNormalization.DiscCentre, #[
      (`JainFirst.Unconditional.DiscPhysicalNormalization.trineFibreDisc_nonconstant, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.exists_trineFibreDisc_immersed_point, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.OriginalDiscCentre, "inductive"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.originalDiscCentre, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.originalDiscCentre_mem_open, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.originalDiscCentre_injective, "theorem")]),
    (`JainFirst.Unconditional.DiscPhysicalNormalization.MovingEvaluation, #[
      (`JainFirst.Unconditional.DiscPhysicalNormalization.nativeEvaluation, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.exists_nativeEvaluation_local_modulus, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.continuous_nativeEvaluation, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.measuredEvaluation, "definition"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.measuredEvaluation_apply, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.continuous_measuredEvaluation, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.transported_measuredEvaluation_eq, "theorem"),
      (`JainFirst.Unconditional.DiscPhysicalNormalization.continuous_moving_measuredEvaluation, "theorem")]),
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
      (`JainFirst.Unconditional.DiscPhysicalNormalization.measuredCompactField_readback, "theorem")])]
  unless scopes.size == 8 do
    throwError "Physical disc normalization must audit exactly eight implementation origins"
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
  unless checkedPublic.size == 82 do
    throwError "Physical disc normalization must audit exactly eighty-two required public heads"
  let summary := Json.mkObj [
    ("origins", toJson checkedOwners.size),
    ("declarations", toJson declarationCount),
    ("private", toJson privateCount),
    ("required_public", toJson checkedPublic.size),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"DISC_PHYSICAL_NORMALIZATION_SUMMARY {summary.compress}"
