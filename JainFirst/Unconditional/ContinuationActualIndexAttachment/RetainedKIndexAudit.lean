module

public import JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperSelectionWithGeometry
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperSelectionWithGeometry
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedCollaredClass
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedCollaredClass
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKAnalyticLoop
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKAnalyticLoop
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeAllChords
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeAllChords
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeRegularIndex
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeRegularIndex
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeRelativeIndex
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeRelativeIndex
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeSelection
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeSelection
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNormalizedState
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNormalizedState
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKPacket
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKPacket
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKPhysicalRelativeIndex
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKPhysicalRelativeIndex
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKRelativeIndex
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKRelativeIndex
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeGeometry
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeGeometry
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeRegularSelection
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeRegularSelection
public import JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeSelectedGeometry
import all JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeSelectedGeometry
import Lean

/-! Audit every implementation origin and the public types for the retained moving family. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 5000000
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperFamilyRegularWithGeometry
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperFamilyRegularWithGeometry.regular
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.residual_paperContinuation_regularWithGeometry
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.residual_paperContinuations_regularWithGeometry
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_oneParameter_for_paperContinuations_withGeometry_mem_open
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_oneParameter_for_paperContinuations_withGeometry_mem_ball
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.retainedNativeChart_fullSides
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.actualCollaredClass_eq_of_fixed_clock_homotopy
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.actualCollaredClass_eq_of_retained_region
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_originalAnalyticLoop_of_normalizedStates
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.SelectedMovingFamilyRegularWithGeometry
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.SelectedMovingFamilyRegularWithGeometry.regular
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.residual_SelectedMovingFamilyRegularWithGeometry
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.residual_retainedK_allChords_withRelativeIndex
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_originalNativeRelativeIndex_of_regularStates
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retainedK_originalNativeRelativeIndex_of_regularAt
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_originalNativeCentreRelativeIndex_of_originalPacketWeight
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retainedK_originalNativeCentreRelativeIndex_of_originalPacketWeight
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_dense_retainedK_nativeRegularAt_withGeometry
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retainedK_nativeRegularSets_withRelativeIndex
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_normalizedState_of_originalSelectedSpectra
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_normalizedState_of_originalPacketWeight
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retainedK_originalPhysicalRelativeIndex_of_originalPacketWeight
#check @JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_originalCollaredRelativeIndex_of_originalPacketWeight
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeMovingGeometry
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_actualMovingContinuation_retainedRegularChart_withGeometry
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeRegularAt
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeRegularAt.nativeRegularAt
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_localRegularParameters_retainingChart
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_dense_nativeRegularAt_retainingCertificate
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.residual_nativeRegularAt_retainingCertificate
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.selectedMoving_retainedRegularChart_of_actualSpectra_withGeometry
#check @JainFirst.Unconditional.ContinuationActualIndexAttachment.selectedMoving_retainedRegularChart_of_originalPacketWeight_withGeometry

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let full := env.setExporting false
  let exported := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperSelectionWithGeometry,
    `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedCollaredClass,
    `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKAnalyticLoop,
    `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeAllChords,
    `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeRegularIndex,
    `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeRelativeIndex,
    `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeSelection,
    `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNormalizedState,
    `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKPacket,
    `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKPhysicalRelativeIndex,
    `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKRelativeIndex,
    `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeGeometry,
    `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeRegularSelection,
    `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeSelectedGeometry]
  let contracts : Array (Name × Name × Bool) := #[
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperFamilyRegularWithGeometry,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperSelectionWithGeometry, false),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperFamilyRegularWithGeometry.regular,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperSelectionWithGeometry, true),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.residual_paperContinuation_regularWithGeometry,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperSelectionWithGeometry, true),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.residual_paperContinuations_regularWithGeometry,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperSelectionWithGeometry, true),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_oneParameter_for_paperContinuations_withGeometry_mem_open,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperSelectionWithGeometry, true),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_oneParameter_for_paperContinuations_withGeometry_mem_ball,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperSelectionWithGeometry, true),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.retainedNativeChart_fullSides,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedCollaredClass, true),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.actualCollaredClass_eq_of_fixed_clock_homotopy,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedCollaredClass, true),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.actualCollaredClass_eq_of_retained_region,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedCollaredClass, true),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_originalAnalyticLoop_of_normalizedStates,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKAnalyticLoop, true),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SelectedMovingFamilyRegularWithGeometry,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeAllChords, false),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SelectedMovingFamilyRegularWithGeometry.regular,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeAllChords, true),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.residual_SelectedMovingFamilyRegularWithGeometry,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeAllChords, true),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.residual_retainedK_allChords_withRelativeIndex,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeAllChords, true),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_originalNativeRelativeIndex_of_regularStates,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeRegularIndex, true),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retainedK_originalNativeRelativeIndex_of_regularAt,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeRegularIndex, true),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_originalNativeCentreRelativeIndex_of_originalPacketWeight,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeRelativeIndex, true),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retainedK_originalNativeCentreRelativeIndex_of_originalPacketWeight,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeRelativeIndex, true),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_dense_retainedK_nativeRegularAt_withGeometry,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeSelection, true),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retainedK_nativeRegularSets_withRelativeIndex,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeSelection, true),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_normalizedState_of_originalSelectedSpectra,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNormalizedState, true),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_normalizedState_of_originalPacketWeight,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKPacket, true),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retainedK_originalPhysicalRelativeIndex_of_originalPacketWeight,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKPhysicalRelativeIndex, true),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_originalCollaredRelativeIndex_of_originalPacketWeight,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKRelativeIndex, true),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeMovingGeometry,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeGeometry, false),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_actualMovingContinuation_retainedRegularChart_withGeometry,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeGeometry, true),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeRegularAt,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeRegularSelection, false),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeRegularAt.nativeRegularAt,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeRegularSelection, true),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_localRegularParameters_retainingChart,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeRegularSelection, true),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_dense_nativeRegularAt_retainingCertificate,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeRegularSelection, true),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.residual_nativeRegularAt_retainingCertificate,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeRegularSelection, true),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.selectedMoving_retainedRegularChart_of_actualSpectra_withGeometry,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeSelectedGeometry, true),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.selectedMoving_retainedRegularChart_of_originalPacketWeight_withGeometry,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeSelectedGeometry, true)]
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
    logInfo m!"MOVING_K_INDEX_AXIOMS {row.compress}"
  logInfo m!"MOVING_K_INDEX_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
