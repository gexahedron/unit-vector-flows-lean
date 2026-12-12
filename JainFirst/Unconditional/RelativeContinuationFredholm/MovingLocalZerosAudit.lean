module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingContinuity
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingContinuity
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointReadout
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointReadout
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointTrack
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointTrack
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointTails
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointTails
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointCoverage
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointCoverage
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointRegularity
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointRegularity
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointEnergy
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointEnergy
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointRecovery
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointRecovery
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointNative
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointNative
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointLocal
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointLocal
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointFactor
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointFactor
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointChart
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointChart
public import JainFirst.Unconditional.RelativeContinuationFredholm.MovingLocalZeros
import all JainFirst.Unconditional.RelativeContinuationFredholm.MovingLocalZeros
import Lean

/-! Check the retained moving zero charts and all their local auxiliary declarations. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.continuous_compactClock_joint
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.continuous_sectionGaugePhysicalMap_joint
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.physicalMap_from_raw
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.physicalMap_continuousOn
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.exists_joint_readout
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.jointLowerTrack
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.jointLowerTrack_isLagrangian
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.jointLowerTrack_range
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.jointLowerTrack_hasGeometry
#check @JainFirst.Pairwise.NativeSelectedContinuationZeroCharts.movingRelative_physicalSmooth_closedStrip
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.pullback_on_tails
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.reference_difference_decay
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.exists_pullback_neighbourhood
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.exists_joint_coverage
#check @JainFirst.Pairwise.NativeSelectedContinuationZeroCharts.movingRelative_weak
#check @JainFirst.Pairwise.NativeSelectedContinuationZeroCharts.movingRelative_interior
#check @JainFirst.Pairwise.NativeSelectedContinuationZeroCharts.movingRelative_smooth
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.memLp_longitudinal_of_equal_tails
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.moving_structure_at_boundedLength
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.memLp_reference_longitudinal_two
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.whole_sides
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.core_and_longitudinal
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.native_of_completed_zero
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.exists_joint_nativeZero_homeomorph_of_local_factorization
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.exists_local_value_factorization
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.JointZeroChart
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.jointZeroChart
#check @JainFirst.Unconditional.RelativeContinuationFredholm.moving_joint_local_zeros
#check @JainFirst.Unconditional.RelativeContinuationFredholm.moving_original_zero_chart

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingContinuity,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointReadout,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointTrack,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointTails,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointCoverage,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointRegularity,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointEnergy,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointRecovery,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointNative,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointLocal,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointFactor,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointChart,
    `JainFirst.Unconditional.RelativeContinuationFredholm.MovingLocalZeros]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.continuous_compactClock_joint,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingContinuity, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.continuous_sectionGaugePhysicalMap_joint,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingContinuity, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.physicalMap_from_raw,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointReadout, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.physicalMap_continuousOn,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointReadout, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.exists_joint_readout,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointReadout, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.jointLowerTrack,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointTrack, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.jointLowerTrack_isLagrangian,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointTrack, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.jointLowerTrack_range,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointTrack, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.jointLowerTrack_hasGeometry,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointTrack, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationZeroCharts.movingRelative_physicalSmooth_closedStrip,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointTrack, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.pullback_on_tails,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointTails, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.reference_difference_decay,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointTails, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.exists_pullback_neighbourhood,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointTails, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.exists_joint_coverage,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointCoverage, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationZeroCharts.movingRelative_weak,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointRegularity, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationZeroCharts.movingRelative_interior,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointRegularity, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationZeroCharts.movingRelative_smooth,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointRegularity, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.memLp_longitudinal_of_equal_tails,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointEnergy, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.moving_structure_at_boundedLength,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointEnergy, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.memLp_reference_longitudinal_two,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointRecovery, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.whole_sides,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointRecovery, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.core_and_longitudinal,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointRecovery, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.native_of_completed_zero,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointNative, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.exists_joint_nativeZero_homeomorph_of_local_factorization,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointLocal, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.exists_local_value_factorization,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointFactor, "theorem"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.JointZeroChart,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointChart, "definition"),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.Reference.MovingReferenceReadout.jointZeroChart,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingJointChart, "theorem"),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.moving_joint_local_zeros,
      `JainFirst.Unconditional.RelativeContinuationFredholm.MovingLocalZeros, "theorem"),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.moving_original_zero_chart,
      `JainFirst.Unconditional.RelativeContinuationFredholm.MovingLocalZeros, "theorem")]
  for owner in owners do
    unless env.imports.any (fun i ↦ i.module == owner && i.importAll) &&
        env.imports.any (fun i ↦ i.module == owner && i.isExported) do
      throwError m!"missing a direct public import or full import of {owner}"
  let names := (full.constants.fold (init := #[]) fun acc name _ ↦
    match full.getModuleIdxFor? name with
    | some idx => if owners.contains full.header.moduleNames[idx.toNat]! then acc.push name else acc
    | none => acc).qsort Name.quickLt
  let required := contracts.map Prod.fst
  for (head, origin, declKind) in contracts do
    unless names.contains head && exported.contains head && !isPrivateName head do
      throwError m!"missing public contract: {head}"
    let some idx := full.getModuleIdxFor? head
      | throwError m!"missing implementation origin: {head}"
    unless full.header.moduleNames[idx.toNat]! == origin do
      throwError m!"wrong owner of {head}"
    let some info := full.find? head
      | throwError m!"missing contract: {head}"
    match info, declKind with
    | .thmInfo _, "theorem" => pure ()
    | .defnInfo _, "definition" => pure ()
    | .inductInfo _, "inductive" => pure ()
    | _, _ => throwError m!"incorrect declaration kind for {head}"
    if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
      throwError m!"open theorem type: {head}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  for name in names do
    let some info := full.find? name
      | throwError m!"missing declaration: {name}"
    if let .axiomInfo _ := info then throwError m!"new axiom: {name}"
    let axioms ← collectAxioms name
    for ax in axioms do
      unless allowed.contains ax do
        throwError m!"unexpected axiom in {name}: {ax}"
    let some idx := full.getModuleIdxFor? name
      | throwError m!"missing declaration origin: {name}"
    let owner := full.header.moduleNames[idx.toNat]!
    let row := Json.mkObj [
      ("name", toJson name.toString), ("module", toJson owner.toString),
      ("required", toJson (required.contains name)), ("private", toJson (isPrivateName name)),
      ("axioms", toJson (axioms.map Name.toString))]
    logInfo m!"MOVING_JOINT_LOCAL_ZEROS_AXIOMS {row.compress}"
  logInfo m!"MOVING_JOINT_LOCAL_ZEROS_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
