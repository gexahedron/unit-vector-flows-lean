module

public import JainFirst.Unconditional.ContinuationCollaredClass.ActualCutFamilies
public import JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection
public import JainFirst.Unconditional.ContinuationCollaredClass.ClassDifference
public import JainFirst.Unconditional.ContinuationCollaredClass.ClassIdentification
public import JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy
public import JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy
public import JainFirst.Unconditional.ContinuationCollaredClass.CutIndependence
public import JainFirst.Unconditional.ContinuationCollaredClass.RelativeClassDifference
public import JainFirst.Unconditional.ContinuationCollaredClass.RetainedChartGeometry
public import JainFirst.Unconditional.ContinuationCollaredClass.RetainedCharts
public import JainFirst.Unconditional.ContinuationCollaredClass.SelectedClassApplication
public import JainFirst.Unconditional.ContinuationCollaredClass.SelectedRelativeClassApplication
public import JainFirst.Unconditional.ContinuationCollaredClass.SewnCompactTail
public import JainFirst.Unconditional.ContinuationCollaredClass.TailConfinement
public import JainFirst.Unconditional.ContinuationCollaredClass.TransverseCorrection
public import JainFirst.Unconditional.ContinuationCollaredClass.WholeStripComparison
import all JainFirst.Unconditional.ContinuationCollaredClass.ActualCutFamilies
import all JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection
import all JainFirst.Unconditional.ContinuationCollaredClass.ClassDifference
import all JainFirst.Unconditional.ContinuationCollaredClass.ClassIdentification
import all JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy
import all JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy
import all JainFirst.Unconditional.ContinuationCollaredClass.CutIndependence
import all JainFirst.Unconditional.ContinuationCollaredClass.RelativeClassDifference
import all JainFirst.Unconditional.ContinuationCollaredClass.RetainedChartGeometry
import all JainFirst.Unconditional.ContinuationCollaredClass.RetainedCharts
import all JainFirst.Unconditional.ContinuationCollaredClass.SelectedClassApplication
import all JainFirst.Unconditional.ContinuationCollaredClass.SelectedRelativeClassApplication
import all JainFirst.Unconditional.ContinuationCollaredClass.SewnCompactTail
import all JainFirst.Unconditional.ContinuationCollaredClass.TailConfinement
import all JainFirst.Unconditional.ContinuationCollaredClass.TransverseCorrection
import all JainFirst.Unconditional.ContinuationCollaredClass.WholeStripComparison
import Lean

/-! Exhaustive actual-origin audit, including private and generated declarations.
The recursive axiom allowance is exactly the standard three. Compilation
and this audit do not alone accept the original geometric action. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationCollaredClass.ActualCutFamilies,
    `JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection,
    `JainFirst.Unconditional.ContinuationCollaredClass.ClassDifference,
    `JainFirst.Unconditional.ContinuationCollaredClass.ClassIdentification,
    `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy,
    `JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy,
    `JainFirst.Unconditional.ContinuationCollaredClass.CutIndependence,
    `JainFirst.Unconditional.ContinuationCollaredClass.RelativeClassDifference,
    `JainFirst.Unconditional.ContinuationCollaredClass.RetainedChartGeometry,
    `JainFirst.Unconditional.ContinuationCollaredClass.RetainedCharts,
    `JainFirst.Unconditional.ContinuationCollaredClass.SelectedClassApplication,
    `JainFirst.Unconditional.ContinuationCollaredClass.SelectedRelativeClassApplication,
    `JainFirst.Unconditional.ContinuationCollaredClass.SewnCompactTail,
    `JainFirst.Unconditional.ContinuationCollaredClass.TailConfinement,
    `JainFirst.Unconditional.ContinuationCollaredClass.TransverseCorrection,
    `JainFirst.Unconditional.ContinuationCollaredClass.WholeStripComparison]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.eventually_class_difference_eq_original_of_endClocks,
      `JainFirst.Unconditional.ContinuationCollaredClass.RelativeClassDifference, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.continuous_actual_radial_cut_family,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualCutFamilies, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.sewnRadialCutFamily,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualCutFamilies, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.sewnRadialCutFamily_centre,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualCutFamilies, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.sewnRadialCutFamily_attaching,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualCutFamilies, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.sewnRadialCutFamily_lower,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualCutFamilies, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.sewnRadialCutFamily_upper,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualCutFamilies, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.sewnWindowCutFamily,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualCutFamilies, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.sewnCentrePath,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualCutFamilies, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.affineCutPath,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualCutFamilies, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.affineCutPath_zero,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualCutFamilies, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.affineCutPath_one,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualCutFamilies, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedSewnInterval,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedSewnInterval_zero,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedSewnInterval_one,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.retainedSewnParameterHomotopy,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredSquare_lower_mem,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredSquare_upper_mem,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollaredClass,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnWholeSquare,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnWholeSquare_lower_mem,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnWholeSquare_upper_mem,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnWholeClass,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualCollarEndCorrection,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnWholeClass_eq_original_add_endCorrections,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnWholeClass_sub_eq_original_of_endClocks,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.actualSewnWholeClass_sub_eq_original,
      `JainFirst.Unconditional.ContinuationCollaredClass.ActualTransverseCorrection, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.eventually_class_difference_eq_original,
      `JainFirst.Unconditional.ContinuationCollaredClass.ClassDifference, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.eventually_cappedWindow_class_eq_whole,
      `JainFirst.Unconditional.ContinuationCollaredClass.ClassIdentification, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.eventually_cappedWindow_class_identification,
      `JainFirst.Unconditional.ContinuationCollaredClass.ClassIdentification, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.eventually_cappedWindow_class_eq_whole,
      `JainFirst.Unconditional.ContinuationCollaredClass.ClassIdentification, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.eventually_cappedWindow_class_identification,
      `JainFirst.Unconditional.ContinuationCollaredClass.ClassIdentification, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.compactTailBlend,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.compactTailBlend_mem_target,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.compactTailRadialFamily,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.compactTailRadialFamily_zero,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.compactTailRadialFamily_one,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.compactTailRadialFamily_attaching,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.compactTailRadialFamily_center,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.compactTailRadialFamily_side,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.sewSquareFamily,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.sewSquareFamily_fixed_path,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.sewSquareFamily_side,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.negativeTailCoordinate,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.positiveTailCoordinate,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.negativeTailCoordinate_zero,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.negativeTailCoordinate_one,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.positiveTailCoordinate_zero,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.positiveTailCoordinate_one,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.negativeTailCoordinate_le,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.le_positiveTailCoordinate,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.negativeCompactTail,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.positiveCompactTail,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.negativeCompactTail_left,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.negativeCompactTail_right,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.positiveCompactTail_left,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.positiveCompactTail_right,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.compact_negative_tail_in_chart,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.compact_positive_tail_in_chart,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.signedSquareClass_three_restrictions,
      `JainFirst.Unconditional.ContinuationCollaredClass.CompactTailHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.squareSlice,
      `JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.joinCoordinate,
      `JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.continuous_joinCoordinate,
      `JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.joinCoordinate_left_zero,
      `JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.joinCoordinate_right_one,
      `JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.joinCoordinate_left_half,
      `JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.joinCoordinate_right_half,
      `JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.joinSquareFamily,
      `JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.joinSquareFamily_left,
      `JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.joinSquareFamily_right,
      `JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.joinSquareFamily_side,
      `JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.joinSquareFamily_first_half,
      `JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.joinSquareFamily_second_half,
      `JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.signedClass_congr,
      `JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.joinSquareFamily_class,
      `JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.reverseSquareFamily,
      `JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.reverseSquareFamily_class,
      `JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.capped_class_eq_of_continuous_pieces,
      `JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.SmoothCappedWindow.class_eq_of_continuous_pieces,
      `JainFirst.Unconditional.ContinuationCollaredClass.CutHomotopy, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.actual_cut_path_class_eq,
      `JainFirst.Unconditional.ContinuationCollaredClass.CutIndependence, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.FullProductEndpointCaps.eventually_cappedWindow_class_eq,
      `JainFirst.Unconditional.ContinuationCollaredClass.CutIndependence, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductEndpointCaps.eventually_cappedWindow_class_eq,
      `JainFirst.Unconditional.ContinuationCollaredClass.CutIndependence, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.CenteredBoundaryGeometry,
      `JainFirst.Unconditional.ContinuationCollaredClass.RetainedChartGeometry, "inductive"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.CenteredBoundaryGeometry.relabel,
      `JainFirst.Unconditional.ContinuationCollaredClass.RetainedChartGeometry, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.CenteredBoundaryGeometry.ofRate,
      `JainFirst.Unconditional.ContinuationCollaredClass.RetainedCharts, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.CenteredBoundaryGeometry.ofRateAt,
      `JainFirst.Unconditional.ContinuationCollaredClass.RetainedCharts, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.EndpointCapChartsWithGeometry,
      `JainFirst.Unconditional.ContinuationCollaredClass.RetainedCharts, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_endpointCapChartsWithGeometry_of_actualRates,
      `JainFirst.Unconditional.ContinuationCollaredClass.RetainedCharts, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_endpointCapChartsWithGeometry_of_originalPacketWeight,
      `JainFirst.Unconditional.ContinuationCollaredClass.RetainedCharts, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndpointCapChartsWithGeometry,
      `JainFirst.Unconditional.ContinuationCollaredClass.RetainedCharts, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.sameEndpointCapChartsWithGeometry_of_actualRates,
      `JainFirst.Unconditional.ContinuationCollaredClass.RetainedCharts, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedRoundTrip_endpointCapChartsWithGeometry_of_originalPacketWeight,
      `JainFirst.Unconditional.ContinuationCollaredClass.RetainedCharts, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_fullEndpointCapsWithGeometry_of_originalPacketWeight,
      `JainFirst.Unconditional.ContinuationCollaredClass.RetainedCharts, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.SameEndFullProductCapChartsWithGeometry,
      `JainFirst.Unconditional.ContinuationCollaredClass.RetainedCharts, "definition"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.sameEndFullProductCapChartsWithGeometry_of_radialCharts,
      `JainFirst.Unconditional.ContinuationCollaredClass.RetainedCharts, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedRoundTrip_fullEndpointCapChartsWithGeometry_of_originalPacketWeight,
      `JainFirst.Unconditional.ContinuationCollaredClass.RetainedCharts, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_cutIndependentCappedWindows_of_originalPacketWeight,
      `JainFirst.Unconditional.ContinuationCollaredClass.SelectedClassApplication, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedContinuation_collaredClassIdentification_of_originalPacketWeight,
      `JainFirst.Unconditional.ContinuationCollaredClass.SelectedClassApplication, "theorem"),
    (`JainFirst.Pairwise.NativeCylindricalSelectedComparison.selectedRelativeContinuation_collaredClassIdentification_of_originalPacketWeight,
      `JainFirst.Unconditional.ContinuationCollaredClass.SelectedRelativeClassApplication, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.sewnRawInterval,
      `JainFirst.Unconditional.ContinuationCollaredClass.SewnCompactTail, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.sewnRawInterval_zero,
      `JainFirst.Unconditional.ContinuationCollaredClass.SewnCompactTail, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.sewnRawInterval_one,
      `JainFirst.Unconditional.ContinuationCollaredClass.SewnCompactTail, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.endpointSewingMap,
      `JainFirst.Unconditional.ContinuationCollaredClass.SewnCompactTail, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.endpointSewingMap_lower,
      `JainFirst.Unconditional.ContinuationCollaredClass.SewnCompactTail, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.endpointSewingMap_upper,
      `JainFirst.Unconditional.ContinuationCollaredClass.SewnCompactTail, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.actualRawCompactTail,
      `JainFirst.Unconditional.ContinuationCollaredClass.SewnCompactTail, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.actualSewnCompactTailFamily,
      `JainFirst.Unconditional.ContinuationCollaredClass.SewnCompactTail, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.actualSewnCompactTailFamily_finish,
      `JainFirst.Unconditional.ContinuationCollaredClass.SewnCompactTail, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.actualSewnCompactTailFamily_start,
      `JainFirst.Unconditional.ContinuationCollaredClass.SewnCompactTail, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.actualSewnCompactTailFamily_lower,
      `JainFirst.Unconditional.ContinuationCollaredClass.SewnCompactTail, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.actualSewnCompactTailFamily_upper,
      `JainFirst.Unconditional.ContinuationCollaredClass.SewnCompactTail, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.signedCapClass_eq_whole_compact_tail,
      `JainFirst.Unconditional.ContinuationCollaredClass.SewnCompactTail, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.exists_output_tail_in_retained_chart,
      `JainFirst.Unconditional.ContinuationCollaredClass.TailConfinement, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.exists_input_tail_in_retained_chart,
      `JainFirst.Unconditional.ContinuationCollaredClass.TailConfinement, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.interpolated_cut_le,
      `JainFirst.Unconditional.ContinuationCollaredClass.TailConfinement, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.le_interpolated_cut,
      `JainFirst.Unconditional.ContinuationCollaredClass.TailConfinement, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.exists_late_interpolated_cuts_in_retained_charts,
      `JainFirst.Unconditional.ContinuationCollaredClass.TailConfinement, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.squareTransverseReparam,
      `JainFirst.Unconditional.ContinuationCollaredClass.TransverseCorrection, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.squareEndParameterHomotopy,
      `JainFirst.Unconditional.ContinuationCollaredClass.TransverseCorrection, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.signedSquareClass_transverse_reparam_correction,
      `JainFirst.Unconditional.ContinuationCollaredClass.TransverseCorrection, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.signedSquareClass_transverse_reparam_sub,
      `JainFirst.Unconditional.ContinuationCollaredClass.TransverseCorrection, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.physicalWindowCoordinate,
      `JainFirst.Unconditional.ContinuationCollaredClass.WholeStripComparison, "definition"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.physicalWindowCoordinate_zero,
      `JainFirst.Unconditional.ContinuationCollaredClass.WholeStripComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.physicalWindowCoordinate_one,
      `JainFirst.Unconditional.ContinuationCollaredClass.WholeStripComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.compact_negative_clock_plateau,
      `JainFirst.Unconditional.ContinuationCollaredClass.WholeStripComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.compact_positive_clock_plateau,
      `JainFirst.Unconditional.ContinuationCollaredClass.WholeStripComparison, "theorem"),
    (`JainFirst.Unconditional.ContinuationCollaredClass.actual_cappedWindow_class_eq_whole,
      `JainFirst.Unconditional.ContinuationCollaredClass.WholeStripComparison, "theorem")]
  let kindOf : ConstantInfo → String := fun info ↦ match info with
    | .axiomInfo _ => "axiom"
    | .defnInfo _ => "definition"
    | .thmInfo _ => "theorem"
    | .opaqueInfo _ => "opaque"
    | .quotInfo _ => "quotient"
    | .inductInfo _ => "inductive"
    | .ctorInfo _ => "constructor"
    | .recInfo _ => "recursor"
  let mut seenOwners : Array Name := #[]
  for owner in owners do
    if seenOwners.contains owner then
      throwError m!"Duplicate collared-class implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing collared-class implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Collared-class owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Collared-class owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Collared-class owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationCollaredClass." then
      unless owners.contains imp.module do
        throwError m!"Imported collared-class source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate collared-class required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required collared-class head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported collared-class public head: {name}"
    if isPrivateName name then
      throwError m!"Required collared-class public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required collared-class head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required collared-class head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required collared-class head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required collared-class head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required collared-class head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        return (← Meta.ppExpr info.type).pretty
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"COLLARED_CLASS_PUBLIC {row.compress}"
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut allNames : Array Name := #[]
  let mut observedAxioms : Array Name := #[]
  for owner in owners do
    let names := (fullEnv.constants.fold (init := #[]) fun acc name _ ↦
      match fullEnv.getModuleIdxFor? name with
      | none => acc
      | some idx =>
        if fullEnv.header.moduleNames[idx.toNat]! == owner then acc.push name else acc).qsort Name.quickLt
    if names.isEmpty then
      throwError m!"Collared-class actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Collared-class actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive collared-class axiom in {name}: {axiomName}"
        unless moduleAxioms.contains axiomName do
          moduleAxioms := moduleAxioms.push axiomName
        unless observedAxioms.contains axiomName do
          observedAxioms := observedAxioms.push axiomName
      let info := (fullEnv.find? name).get!
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson (kindOf info)),
        ("private", toJson (isPrivateName name)),
        ("exported", toJson (publicEnv.contains name)),
        ("required_public", toJson (seenRequired.contains name)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("axioms", toJson ((axioms.qsort Name.quickLt).map Name.toString))]
      logInfo m!"COLLARED_CLASS_AXIOMS {row.compress}"
    let moduleRequired := required.filter (fun row ↦ row.2.1 == owner)
    let summary := Json.mkObj [
      ("module", toJson owner.toString),
      ("declarations", toJson names.size),
      ("private", toJson ((names.filter isPrivateName).size)),
      ("exported", toJson ((names.filter publicEnv.contains).size)),
      ("required_public", toJson moduleRequired.size),
      ("required_theorems", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "theorem")).size)),
      ("required_definitions", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "definition")).size)),
      ("required_inductives", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "inductive")).size)),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"COLLARED_CLASS_ORIGIN {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun row ↦ row.2.2 == "definition")).size)),
    ("required_inductives", toJson ((required.filter (fun row ↦ row.2.2 == "inductive")).size)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"COLLARED_CLASS_TOTAL {summary.compress}"
