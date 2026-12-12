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
public import JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation
import all JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation
public import JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeTailExtension
import all JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeTailExtension
public import JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeBounds
import all JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeBounds
public import JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeTraces
import all JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeTraces
public import JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeProjectors
import all JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeProjectors
public import JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeSquare
import all JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeSquare
public import JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugePrincipal
import all JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugePrincipal
public import JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeBased
import all JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeBased
public import JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeSigned
import all JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeSigned
public import JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeIndex
import all JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeIndex
public import JainFirst.Unconditional.ContinuationActualIndex.CompactFlowFrameAttachment
import all JainFirst.Unconditional.ContinuationActualIndex.CompactFlowFrameAttachment
public import JainFirst.Unconditional.ContinuationActualIndex.CompactTransferSameGauge
import all JainFirst.Unconditional.ContinuationActualIndex.CompactTransferSameGauge
public import JainFirst.Unconditional.ContinuationActualIndex.CompactFinalizeSameGauge
import all JainFirst.Unconditional.ContinuationActualIndex.CompactFinalizeSameGauge
public import JainFirst.Unconditional.ContinuationActualIndex.CompactOneEndFlowFrame
import all JainFirst.Unconditional.ContinuationActualIndex.CompactOneEndFlowFrame
public import JainFirst.Unconditional.ContinuationActualIndex.CompactFlowFrameArea
import all JainFirst.Unconditional.ContinuationActualIndex.CompactFlowFrameArea
public import JainFirst.Unconditional.ContinuationActualIndex.CompactCompletedIndex
import all JainFirst.Unconditional.ContinuationActualIndex.CompactCompletedIndex
public import JainFirst.Unconditional.ContinuationActualIndex.CompactChartPrincipal
import all JainFirst.Unconditional.ContinuationActualIndex.CompactChartPrincipal
public import JainFirst.Unconditional.ContinuationActualIndex.CompactTraceLagrangian
import all JainFirst.Unconditional.ContinuationActualIndex.CompactTraceLagrangian
public import JainFirst.Unconditional.ContinuationActualIndex.CompactBasedFlow
import all JainFirst.Unconditional.ContinuationActualIndex.CompactBasedFlow
public import JainFirst.Unconditional.ContinuationActualIndex.CompactChartIndex
import all JainFirst.Unconditional.ContinuationActualIndex.CompactChartIndex
import Lean

/-! Audit selected moving continuations and the full-chord reduction of the original compact state operator. -/

set_option pp.proofs true
set_option pp.maxSteps 500000
set_option pp.deepTerms true
set_option maxHeartbeats 6000000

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
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.clock
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.leftTime
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.rightTime
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.gauge
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.map
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.invMap
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.leftTime_mem
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.rightTime_mem
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.leftTime_contDiff
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.rightTime_contDiff
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.map_apply
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.invMap_map
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.map_invMap
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.gauge_of_nonpos
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.gauge_of_one_le
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.gauge_at_lower_edge
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.map_contDiffOn
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.invMap_contDiffOn
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.map_preserves
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.invMap_preserves
#check @JainFirst.Unconditional.ContinuationActualIndex.exists_contDiffOne_eqOn_closedInterval
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.exists_map_firstDerivative_bound
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.exists_invMap_firstDerivative_bound
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.traces
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.ends
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.on_tails
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.exists_stripMaps
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.edge_mem
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.exists_projectors
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.exists_square
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.transport_eq
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.lagrangian_comap
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.exists_principal
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.based
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.based_zero
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.based_smooth
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.based_inv_smooth
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.based_cancels
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.based_apply
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.based_disjoint
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.exists_cancelling_extension
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.based_signed
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.index_of_attachments
#check @JainFirst.Pairwise.NativeSelectedContinuationFredholm.exists_compactEndAttachment_withFlowFrame
#check @JainFirst.Pairwise.NativeSelectedContinuationFredholm.ContinuationSectionCoefficients.exactPhysicalEndAttachment_sameGauge
#check @JainFirst.Pairwise.NativeSelectedContinuationFredholm.CompactRetainedEnd.finalize_sameGauge
#check @JainFirst.Pairwise.NativeSelectedContinuationFredholm.exactCompactOneEnd_withFlowFrame
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.form_transport
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.flow_preserves
#check @JainFirst.Pairwise.NativeSelectedContinuationFredholm.ContinuationSectionCoefficients.completed_index_of_full_attachments
#check @JainFirst.Pairwise.NativeSelectedContinuationFredholm.exists_matchingCompactChartPrincipal
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.trace_lagrangian
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.round
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.round_compatible
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.round_matrix
#check @JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.based_actual_flow
#check @JainFirst.Pairwise.NativeSelectedContinuationFredholm.actualCompactRetainedChart_normalizedIndex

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
    `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeSelectedGeometry,
    `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation,
    `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeTailExtension,
    `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeBounds,
    `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeTraces,
    `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeProjectors,
    `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeSquare,
    `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugePrincipal,
    `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeBased,
    `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeSigned,
    `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeIndex,
    `JainFirst.Unconditional.ContinuationActualIndex.CompactFlowFrameAttachment,
    `JainFirst.Unconditional.ContinuationActualIndex.CompactTransferSameGauge,
    `JainFirst.Unconditional.ContinuationActualIndex.CompactFinalizeSameGauge,
    `JainFirst.Unconditional.ContinuationActualIndex.CompactOneEndFlowFrame,
    `JainFirst.Unconditional.ContinuationActualIndex.CompactFlowFrameArea,
    `JainFirst.Unconditional.ContinuationActualIndex.CompactCompletedIndex,
    `JainFirst.Unconditional.ContinuationActualIndex.CompactChartPrincipal,
    `JainFirst.Unconditional.ContinuationActualIndex.CompactTraceLagrangian,
    `JainFirst.Unconditional.ContinuationActualIndex.CompactBasedFlow,
    `JainFirst.Unconditional.ContinuationActualIndex.CompactChartIndex]
  let contracts : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperFamilyRegularWithGeometry,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperSelectionWithGeometry, "definition"),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperFamilyRegularWithGeometry.regular,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperSelectionWithGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.residual_paperContinuation_regularWithGeometry,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperSelectionWithGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.residual_paperContinuations_regularWithGeometry,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperSelectionWithGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_oneParameter_for_paperContinuations_withGeometry_mem_open,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperSelectionWithGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_oneParameter_for_paperContinuations_withGeometry_mem_ball,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.PaperSelectionWithGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.retainedNativeChart_fullSides,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedCollaredClass, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.actualCollaredClass_eq_of_fixed_clock_homotopy,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedCollaredClass, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.actualCollaredClass_eq_of_retained_region,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedCollaredClass, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_originalAnalyticLoop_of_normalizedStates,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKAnalyticLoop, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SelectedMovingFamilyRegularWithGeometry,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeAllChords, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SelectedMovingFamilyRegularWithGeometry.regular,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeAllChords, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.residual_SelectedMovingFamilyRegularWithGeometry,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeAllChords, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.residual_retainedK_allChords_withRelativeIndex,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeAllChords, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_originalNativeRelativeIndex_of_regularStates,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeRegularIndex, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retainedK_originalNativeRelativeIndex_of_regularAt,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeRegularIndex, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_originalNativeCentreRelativeIndex_of_originalPacketWeight,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeRelativeIndex, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retainedK_originalNativeCentreRelativeIndex_of_originalPacketWeight,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeRelativeIndex, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_dense_retainedK_nativeRegularAt_withGeometry,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeSelection, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retainedK_nativeRegularSets_withRelativeIndex,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNativeSelection, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_normalizedState_of_originalSelectedSpectra,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKNormalizedState, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_normalizedState_of_originalPacketWeight,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKPacket, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.exists_retainedK_originalPhysicalRelativeIndex_of_originalPacketWeight,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKPhysicalRelativeIndex, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedK_originalCollaredRelativeIndex_of_originalPacketWeight,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedKRelativeIndex, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeMovingGeometry,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeGeometry, "definition"),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_actualMovingContinuation_retainedRegularChart_withGeometry,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeRegularAt,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeRegularSelection, "definition"),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeRegularAt.nativeRegularAt,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeRegularSelection, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_localRegularParameters_retainingChart,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeRegularSelection, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.exists_dense_nativeRegularAt_retainingCertificate,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeRegularSelection, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.residual_nativeRegularAt_retainingCertificate,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeRegularSelection, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.selectedMoving_retainedRegularChart_of_actualSpectra_withGeometry,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeSelectedGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndexAttachment.selectedMoving_retainedRegularChart_of_originalPacketWeight_withGeometry,
      `JainFirst.Unconditional.ContinuationActualIndexAttachment.RetainedNativeSelectedGeometry, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.clock,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation, "definition"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.leftTime,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation, "definition"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.rightTime,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation, "definition"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.gauge,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation, "definition"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.map,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation, "definition"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.invMap,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation, "definition"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.leftTime_mem,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.rightTime_mem,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.leftTime_contDiff,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.rightTime_contDiff,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.map_apply,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.invMap_map,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.map_invMap,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.gauge_of_nonpos,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.gauge_of_one_le,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.gauge_at_lower_edge,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.map_contDiffOn,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.invMap_contDiffOn,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.map_preserves,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.invMap_preserves,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeInterpolation, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.exists_contDiffOne_eqOn_closedInterval,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeTailExtension, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.exists_map_firstDerivative_bound,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeBounds, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.exists_invMap_firstDerivative_bound,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeBounds, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.traces,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeTraces, "definition"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.ends,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeTraces, "definition"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.on_tails,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeTraces, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.exists_stripMaps,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeTraces, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.edge_mem,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeProjectors, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.exists_projectors,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeProjectors, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.exists_square,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeSquare, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.transport_eq,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugePrincipal, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.lagrangian_comap,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugePrincipal, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.exists_principal,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugePrincipal, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.based,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeBased, "definition"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.based_zero,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeBased, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.based_smooth,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeBased, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.based_inv_smooth,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeBased, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.based_cancels,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeBased, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.based_apply,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeBased, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.based_disjoint,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeBased, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.exists_cancelling_extension,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeBased, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.based_signed,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeSigned, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.index_of_attachments,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactEndGaugeIndex, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.exists_compactEndAttachment_withFlowFrame,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactFlowFrameAttachment, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.ContinuationSectionCoefficients.exactPhysicalEndAttachment_sameGauge,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactTransferSameGauge, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.CompactRetainedEnd.finalize_sameGauge,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactFinalizeSameGauge, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.exactCompactOneEnd_withFlowFrame,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactOneEndFlowFrame, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.form_transport,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactFlowFrameArea, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.flow_preserves,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactFlowFrameArea, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.ContinuationSectionCoefficients.completed_index_of_full_attachments,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactCompletedIndex, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.exists_matchingCompactChartPrincipal,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactChartPrincipal, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.trace_lagrangian,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactTraceLagrangian, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.round,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactBasedFlow, "definition"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.round_compatible,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactBasedFlow, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.round_matrix,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactBasedFlow, "theorem"),
    (`JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge.based_actual_flow,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactBasedFlow, "theorem"),
    (`JainFirst.Pairwise.NativeSelectedContinuationFredholm.actualCompactRetainedChart_normalizedIndex,
      `JainFirst.Unconditional.ContinuationActualIndex.CompactChartIndex, "theorem")]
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
    logInfo m!"MOVING_K_INDEX_AXIOMS {row.compress}"
  logInfo m!"MOVING_K_INDEX_CHECKED {names.size} declarations, {(names.filter isPrivateName).size} private"
