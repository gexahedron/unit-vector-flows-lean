module

public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEnergy
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEnergy
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeCoverage
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeCoverage
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeRecovery
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeRecovery
public import JainFirst.Pairwise.NativeRelativeContinuationSectionCompactRegularity
import all JainFirst.Pairwise.NativeRelativeContinuationSectionCompactRegularity
public import JainFirst.Pairwise.NativeRelativeContinuationSectionMovingHomeomorph
import all JainFirst.Pairwise.NativeRelativeContinuationSectionMovingHomeomorph
public import JainFirst.Unconditional.RelativeHomotopyChartCover.NativeTransitions
import all JainFirst.Unconditional.RelativeHomotopyChartCover.NativeTransitions
public import JainFirst.Unconditional.RelativeContinuationFredholm.CompactLocalZeros
import all JainFirst.Unconditional.RelativeContinuationFredholm.CompactLocalZeros
import Lean

/-! Check the actual homeomorphism, both graph applications and all owned declarations. -/

set_option pp.proofs true
set_option pp.deepTerms true
set_option pp.maxSteps 500000
set_option maxHeartbeats 5000000
#check @JainFirst.Floer.ConfinedContinuationEnergy.exists_continuationDensity_bound_on_compact_of_structure_cap_at
#check @JainFirst.Floer.ConfinedContinuationEnergy.continuationFiniteEnergy_of_longitudinal_memLp_of_structure_cap_at
#check @JainFirst.Pairwise.NativeRelativeContinuationSection.compactRelative_structure_at_boundedLength
#check @JainFirst.Pairwise.NativeRelativeContinuationSection.compactRelative_finiteEnergy_of_longitudinal_memLp
#check @JainFirst.Pairwise.CobordismFixedBoundaryCompactTube.exists_nativeWeightedRecovery_fixed_tracePlanes
#check @JainFirst.Pairwise.NativeRelativeContinuationSection.exists_compactReference_joint_neighborhood
#check @JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.exists_joint_native_coverage
#check @JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.compact_sides
#check @JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.memLp_longitudinal_two
#check @JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.native_of_completed_zero
#check @JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.background_smooth
#check @JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.completed_zero_isWeakCauchyRiemannOn
#check @JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.completed_zero_smooth_interior
#check @JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.completed_zero_smooth_closedStrip
#check @JainFirst.Pairwise.NativeRelativeContinuationMoving.exists_joint_nativeZero_homeomorph_of_value_factorization
#check @JainFirst.Unconditional.RelativeContinuationFredholm.CompactJointZeroChart
#check @JainFirst.Unconditional.RelativeContinuationFredholm.compactJointZeroChart_of_retained
#check @JainFirst.Unconditional.RelativeContinuationFredholm.OriginalCompactLocalZerosAt
#check @JainFirst.Unconditional.RelativeContinuationFredholm.exists_originalCompactLocalZeros_of_endpointSupplier
#check @JainFirst.Unconditional.RelativeContinuationFredholm.exists_selectedCompactRelative_localZeros
#check @JainFirst.Unconditional.RelativeContinuationFredholm.exists_ordinaryRelative_localZeros
#check @JainFirst.Unconditional.RelativeHomotopyChartCover.exists_originalZeroChart_of_open_map_space
#check @JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart.restrictTime
#check @JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart.overlap
#check @JainFirst.Unconditional.RelativeContinuationFredholm.CompactJointZeroChart.original

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEnergy,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeCoverage,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeRecovery,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactRegularity,
    `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingHomeomorph,
    `JainFirst.Unconditional.RelativeHomotopyChartCover.NativeTransitions,
    `JainFirst.Unconditional.RelativeContinuationFredholm.CompactLocalZeros]
  let contracts : Array (Name × Name × Bool) := #[
    (`JainFirst.Floer.ConfinedContinuationEnergy.exists_continuationDensity_bound_on_compact_of_structure_cap_at,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEnergy, true),
    (`JainFirst.Floer.ConfinedContinuationEnergy.continuationFiniteEnergy_of_longitudinal_memLp_of_structure_cap_at,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEnergy, true),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.compactRelative_structure_at_boundedLength,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEnergy, true),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.compactRelative_finiteEnergy_of_longitudinal_memLp,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactEnergy, true),
    (`JainFirst.Pairwise.CobordismFixedBoundaryCompactTube.exists_nativeWeightedRecovery_fixed_tracePlanes,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeCoverage, true),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.exists_compactReference_joint_neighborhood,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeCoverage, true),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.exists_joint_native_coverage,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeCoverage, true),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.compact_sides,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeRecovery, true),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.memLp_longitudinal_two,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeRecovery, true),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.native_of_completed_zero,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactNativeRecovery, true),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.background_smooth,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactRegularity, true),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.completed_zero_isWeakCauchyRiemannOn,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactRegularity, true),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.completed_zero_smooth_interior,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactRegularity, true),
    (`JainFirst.Pairwise.NativeRelativeContinuationSection.RetainedCompactSectionConstruction.completed_zero_smooth_closedStrip,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionCompactRegularity, true),
    (`JainFirst.Pairwise.NativeRelativeContinuationMoving.exists_joint_nativeZero_homeomorph_of_value_factorization,
      `JainFirst.Pairwise.NativeRelativeContinuationSectionMovingHomeomorph, true),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.CompactJointZeroChart,
      `JainFirst.Unconditional.RelativeContinuationFredholm.CompactLocalZeros, false),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.compactJointZeroChart_of_retained,
      `JainFirst.Unconditional.RelativeContinuationFredholm.CompactLocalZeros, true),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.OriginalCompactLocalZerosAt,
      `JainFirst.Unconditional.RelativeContinuationFredholm.CompactLocalZeros, false),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.exists_originalCompactLocalZeros_of_endpointSupplier,
      `JainFirst.Unconditional.RelativeContinuationFredholm.CompactLocalZeros, true),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.exists_selectedCompactRelative_localZeros,
      `JainFirst.Unconditional.RelativeContinuationFredholm.CompactLocalZeros, true),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.exists_ordinaryRelative_localZeros,
      `JainFirst.Unconditional.RelativeContinuationFredholm.CompactLocalZeros, true),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.exists_originalZeroChart_of_open_map_space,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.NativeTransitions, true),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart.restrictTime,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.NativeTransitions, true),
    (`JainFirst.Unconditional.RelativeHomotopyChartCover.OriginalZeroChart.overlap,
      `JainFirst.Unconditional.RelativeHomotopyChartCover.NativeTransitions, true),
    (`JainFirst.Unconditional.RelativeContinuationFredholm.CompactJointZeroChart.original,
      `JainFirst.Unconditional.RelativeContinuationFredholm.CompactLocalZeros, true)]
  for owner in owners do
    unless env.imports.any (fun i ↦ i.module == owner && i.importAll) &&
        env.imports.any (fun i ↦ i.module == owner && i.isExported) do
      throwError m!"missing direct public or import-all view of {owner}"
  let names := (full.constants.fold (init := #[]) fun acc name _ ↦
    match full.getModuleIdxFor? name with
    | some idx => if owners.contains full.header.moduleNames[idx.toNat]! then acc.push name else acc
    | none => acc).qsort Name.quickLt
  let required := contracts.map Prod.fst
  for (head, origin, isTheorem) in contracts do
    unless names.contains head && exported.contains head && !isPrivateName head do
      throwError m!"missing public contract: {head}"
    let some idx := full.getModuleIdxFor? head
      | throwError m!"missing implementation origin: {head}"
    unless full.header.moduleNames[idx.toNat]! == origin do
      throwError m!"wrong owner of {head}"
    let some info := full.find? head
      | throwError m!"missing contract: {head}"
    match info, isTheorem with
    | .thmInfo _, true => pure ()
    | .defnInfo _, false => pure ()
    | _, _ => throwError m!"incorrect declaration kind: {head}"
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
    logInfo m!"COMPACT_LOCAL_ZEROS_AXIOMS {row.compress}"
  logInfo m!"COMPACT_LOCAL_ZEROS_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
