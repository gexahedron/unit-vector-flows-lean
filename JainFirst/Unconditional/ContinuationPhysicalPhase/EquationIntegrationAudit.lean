module

public import JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment
public import JainFirst.Unconditional.ContinuationPhysicalPhase.CompactContinuity
public import JainFirst.Unconditional.ContinuationPhysicalPhase.CompactNativeContinuity
public import JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase
public import JainFirst.Unconditional.ContinuationPhysicalPhase.CompactReference
public import JainFirst.Unconditional.ContinuationPhysicalPhase.CompactTube
public import JainFirst.Unconditional.ContinuationPhysicalPhase.ComparisonContinuity
public import JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentDerivative
public import JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentTest
public import JainFirst.Unconditional.ContinuationPhysicalPhase.DualContinuity
public import JainFirst.Unconditional.ContinuationPhysicalPhase.EquationPredecessor
public import JainFirst.Unconditional.ContinuationPhysicalPhase.FiniteProbeContinuity
public import JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice
public import JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment
public import JainFirst.Unconditional.ContinuationPhysicalPhase.MovingContinuity
public import JainFirst.Unconditional.ContinuationPhysicalPhase.MovingNativeContinuity
public import JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase
public import JainFirst.Unconditional.ContinuationPhysicalPhase.MovingReference
public import JainFirst.Unconditional.ContinuationPhysicalPhase.MovingTube
public import JainFirst.Unconditional.ContinuationPhysicalPhase.NativeContract
public import JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback
public import JainFirst.Unconditional.ContinuationPhysicalPhase.NativePhaseContinuity
public import JainFirst.Unconditional.ContinuationPhysicalPhase.NativeProbeContinuity
public import JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract
public import JainFirst.Unconditional.ContinuationPhysicalPhase.PaperReferences
public import JainFirst.Unconditional.ContinuationPhysicalPhase.PhysicalPullback
public import JainFirst.Unconditional.ContinuationPhysicalPhase.Ray
public import JainFirst.Unconditional.ContinuationPhysicalPhase.Readout
public import JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest
public import JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceCovector
public import JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame
public import JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase
public import JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment
public import JainFirst.Unconditional.ContinuationPhysicalPhase.SourceProbes
import all JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment
import all JainFirst.Unconditional.ContinuationPhysicalPhase.CompactContinuity
import all JainFirst.Unconditional.ContinuationPhysicalPhase.CompactNativeContinuity
import all JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase
import all JainFirst.Unconditional.ContinuationPhysicalPhase.CompactReference
import all JainFirst.Unconditional.ContinuationPhysicalPhase.CompactTube
import all JainFirst.Unconditional.ContinuationPhysicalPhase.ComparisonContinuity
import all JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentDerivative
import all JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentTest
import all JainFirst.Unconditional.ContinuationPhysicalPhase.DualContinuity
import all JainFirst.Unconditional.ContinuationPhysicalPhase.EquationPredecessor
import all JainFirst.Unconditional.ContinuationPhysicalPhase.FiniteProbeContinuity
import all JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice
import all JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment
import all JainFirst.Unconditional.ContinuationPhysicalPhase.MovingContinuity
import all JainFirst.Unconditional.ContinuationPhysicalPhase.MovingNativeContinuity
import all JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase
import all JainFirst.Unconditional.ContinuationPhysicalPhase.MovingReference
import all JainFirst.Unconditional.ContinuationPhysicalPhase.MovingTube
import all JainFirst.Unconditional.ContinuationPhysicalPhase.NativeContract
import all JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback
import all JainFirst.Unconditional.ContinuationPhysicalPhase.NativePhaseContinuity
import all JainFirst.Unconditional.ContinuationPhysicalPhase.NativeProbeContinuity
import all JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract
import all JainFirst.Unconditional.ContinuationPhysicalPhase.PaperReferences
import all JainFirst.Unconditional.ContinuationPhysicalPhase.PhysicalPullback
import all JainFirst.Unconditional.ContinuationPhysicalPhase.Ray
import all JainFirst.Unconditional.ContinuationPhysicalPhase.Readout
import all JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest
import all JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceCovector
import all JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame
import all JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase
import all JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment
import all JainFirst.Unconditional.ContinuationPhysicalPhase.SourceProbes
import Lean

/-! Exhaustive actual-origin and recursive Std3 audit for the selected
continuation equation/physical-phase integration.

The complete checking tail is retained from the original phase audit.
The inventory extends the reviewed 264-head integration audit with the
one generic normalization theorem in ComponentTest.
It contains 34 implementation owners and 265 required public heads,
including structure constructors, with 57 expanded definition bodies.

The exact current predecessor, primary source and original main tree
are recorded in the immutable integration inventory. Every implementation
origin, including private and generated declarations, is inspected.
Public heads must be exported by the correct original module.
Full compiler and final contract acceptance remain pending. -/

open Lean Elab Command

run_cmd do
  let env ← getEnv
  let fullEnv := env.setExporting false
  let publicEnv := env.setExporting true
  let owners : Array Name := #[
    `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactContinuity,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactNativeContinuity,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactReference,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactTube,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.ComparisonContinuity,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentDerivative,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentTest,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.DualContinuity,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.EquationPredecessor,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.FiniteProbeContinuity,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingContinuity,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingNativeContinuity,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingReference,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingTube,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeContract,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.NativePhaseContinuity,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeProbeContinuity,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperReferences,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.PhysicalPullback,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.Ray,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.Readout,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceCovector,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment,
    `JainFirst.Unconditional.ContinuationPhysicalPhase.SourceProbes]
  let required : Array (Name × Name × String) := #[
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negativeEndPoint, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positiveEndPoint, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negativeEndSquare, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positiveEndSquare, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negativeEndPoint_eq_sub, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positiveEndPoint_eq_sub, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negativeEndPoint_closed, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positiveEndPoint_closed, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.rotation_rightFactor_ratio, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negative_preglue_at_endPoint, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negative_frame_at_endPoint, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negative_end_anchor_eq, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negative_end_frame_ratio, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negativeEndComparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negative_end_ambient_comparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positive_preglue_at_endPoint, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positive_frame_at_endPoint, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positive_end_anchor_eq, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positive_end_frame_ratio, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positiveEndComparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positive_end_ambient_comparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuous_negativeEndComparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuous_positiveEndComparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase.continuousOn_comparison_of_native, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactNativeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase.continuousOn_pulled_functional_of_native, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactNativeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase.exists_native_phase_neighborhood, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactNativeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase.exists_original_gauge_phase_neighborhood, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactNativeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase.continuousOn_comparison_of_native, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactNativeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase.continuousOn_pulled_functional_of_native, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactNativeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase.exists_native_phase_neighborhood, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactNativeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase.exists_original_gauge_phase_neighborhood, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactNativeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase, "inductive"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase.mk, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase, "constructor"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.nonempty_negativeCompactPhase, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase.comparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase.functional, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase.functional_ne_zero, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase.slice, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase.slice_closed_codim_one, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase.pullback, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase.continuous_comparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase.continuous_pulled_functional, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase, "inductive"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase.mk, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase, "constructor"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.nonempty_positiveCompactPhase, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase.comparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase.functional, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase.functional_ne_zero, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase.slice, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase.slice_closed_codim_one, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase.pullback, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase.continuous_comparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase.continuous_pulled_functional, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negative_compact_reference_centre, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactReference, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_negative_compact_physical_reference, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactReference, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positive_compact_reference_centre, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactReference, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_positive_compact_physical_reference, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactReference, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negative_end_tube_comparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positive_end_tube_comparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.CompactTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuous_comparison_of_ambient, `JainFirst.Unconditional.ContinuationPhysicalPhase.ComparisonContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.readout_alignment_derivative, `JainFirst.Unconditional.ContinuationPhysicalPhase.ComparisonContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuous_alignment_of_readout_eq, `JainFirst.Unconditional.ContinuationPhysicalPhase.ComparisonContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_native_longitudinal_ne_zero, `JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentDerivative, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_framed_longitudinal_ne_zero, `JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentDerivative, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_normalized_physical_component_test, `JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuous_scalarRawRead_covector, `JainFirst.Unconditional.ContinuationPhysicalPhase.DualContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuous_ambientFunctional_variableFrame, `JainFirst.Unconditional.ContinuationPhysicalPhase.DualContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuous_pulled_sourceFunctional_variableFrame, `JainFirst.Unconditional.ContinuationPhysicalPhase.DualContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuous_pulled_literalPhaseFunctional_variableTwist, `JainFirst.Unconditional.ContinuationPhysicalPhase.DualContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.tendsto_isometry_apply_of_moving_test, `JainFirst.Unconditional.ContinuationPhysicalPhase.FiniteProbeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.tendsto_continuousLinearMap_of_basis, `JainFirst.Unconditional.ContinuationPhysicalPhase.FiniteProbeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuousAt_isometry_of_moving_basis_probes, `JainFirst.Unconditional.ContinuationPhysicalPhase.FiniteProbeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuousOn_isometry_of_source_ball_probes, `JainFirst.Unconditional.ContinuationPhysicalPhase.FiniteProbeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_sourceFunctional_positive, `JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_sourceFunctional_rightInverse, `JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.sourceFunctional_surjective, `JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.sourceFunctional_ne_zero, `JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.sourceFunctional_closed_codim_one, `JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.literalPhaseFunctional_nonzero_surjective, `JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_literalPhaseFunctional_rightInverse, `JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.literalPhaseFunctional_closed_codim_one, `JainFirst.Unconditional.ContinuationPhysicalPhase.LinearSlice, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negative_end_taperedGaugeClock, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positive_end_taperedGaugeClock, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.movingSphereModel, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.movingFibreReindex, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.movingSphereLift, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.movingSphereLift_planar, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.movingSphereLift_spheres, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.movingAssemble_sphereLift, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negative_moving_preglue_at_endPoint, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negative_moving_frame_at_endPoint, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negative_moving_end_anchor_eq, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negative_moving_end_frame_ratio, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negativeMovingSphereComparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negative_moving_sphere_comparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negativeMovingEndComparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negative_moving_end_ambient_comparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negative_moving_pullback_at_endPoint, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negative_moving_pullback_comparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negative_moving_taper_comparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positive_moving_preglue_at_endPoint, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positive_moving_frame_at_endPoint, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positive_moving_end_anchor_eq, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positive_moving_end_frame_ratio, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positiveMovingSphereComparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positive_moving_sphere_comparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positiveMovingEndComparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positive_moving_end_ambient_comparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positive_moving_pullback_at_endPoint, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positive_moving_pullback_comparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positive_moving_taper_comparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.movingContinuityBaseNormedGroup, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingContinuity, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.movingContinuityBaseNormedSpace, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingContinuity, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.movingContinuityFeatureNormedSpace, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingContinuity, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuous_negativeMovingEndComparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuous_positiveMovingEndComparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeMovingPhase.continuousOn_alignment_of_native, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingNativeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeMovingPhase.continuousOn_pulled_functional_of_native, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingNativeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeMovingPhase.exists_native_phase_neighborhood, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingNativeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeMovingPhase.exists_original_gauge_phase_neighborhood, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingNativeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveMovingPhase.continuousOn_alignment_of_native, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingNativeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveMovingPhase.continuousOn_pulled_functional_of_native, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingNativeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveMovingPhase.exists_native_phase_neighborhood, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingNativeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveMovingPhase.exists_original_gauge_phase_neighborhood, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingNativeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeMovingPhase, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase, "inductive"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeMovingPhase.mk, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase, "constructor"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.nonempty_negativeMovingPhase, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeMovingPhase.alignment, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeMovingPhase.functional, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeMovingPhase.functional_nonzero, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeMovingPhase.functional_surjective, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeMovingPhase.kernel_closed_codim_one, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeMovingPhase.pullback, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeMovingPhase.continuous_alignment, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeMovingPhase.continuous_pulled_functional, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveMovingPhase, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase, "inductive"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveMovingPhase.mk, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase, "constructor"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.nonempty_positiveMovingPhase, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveMovingPhase.alignment, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveMovingPhase.functional, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveMovingPhase.functional_nonzero, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveMovingPhase.functional_surjective, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveMovingPhase.kernel_closed_codim_one, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveMovingPhase.pullback, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveMovingPhase.continuous_alignment, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveMovingPhase.continuous_pulled_functional, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingPhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negative_moving_reference_centre, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingReference, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_negative_moving_physical_reference, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingReference, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positive_moving_reference_centre, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingReference, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_positive_moving_physical_reference, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingReference, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.negative_moving_end_tube_comparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.positive_moving_end_tube_comparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.MovingTube, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.HasLocalGaugeNativeC0, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeContract, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.nativeGaugeParameterInclusion, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuous_nativeGaugeParameterInclusion, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.nativeGaugeParameterInclusion_base, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.nativeGaugeParameterInclusion_gauge, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.isOpen_nativeParameterNeighborhood, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.base_mem_nativeParameterNeighborhood, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.nativeParameterPullback_region, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.nativeParameterPullback_continuousOn, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.HasLocalGaugeNativeC0.pullbackParameters, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeParameterPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuousOn_pulled_sourceFunctional_variableFrame, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativePhaseContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalReferencePhase.continuousOn_pulled_functional, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativePhaseContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuous_gauged_source_probe, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeProbeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuousOn_aligned_source_probe_of_native, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeProbeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuousAt_alignment_of_local_native, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeProbeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuousOn_alignment_of_native, `JainFirst.Unconditional.ContinuationPhysicalPhase.NativeProbeContinuity, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.HasOriginalNativeGauges, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.SameOriginalGaugePhaseContinuity, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalPhysicalPhaseSlice, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract, "inductive"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalPhysicalPhaseSlice.mk, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract, "constructor"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase.toOriginalPhysicalPhaseSlice, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase.toOriginalPhysicalPhaseSlice, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeMovingPhase.toOriginalPhysicalPhaseSlice, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveMovingPhase.toOriginalPhysicalPhaseSlice, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.RetainedCompactPhasePredecessor, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.RetainedCompactPhaseContract, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract, "inductive"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.RetainedCompactPhaseContract.mk, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract, "constructor"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.retainedCompactPhaseContract, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.RetainedMovingPhasePredecessor, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.RetainedMovingPhaseContract, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract, "inductive"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.RetainedMovingPhaseContract.mk, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract, "constructor"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.retainedMovingPhaseContract, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhasePredecessor, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.paperPhaseContract, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.nonempty_paperPhaseContract, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.RetainedCompactPhysicalReferences, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperReferences, "inductive"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.RetainedCompactPhysicalReferences.mk, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperReferences, "constructor"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.retainedCompactPhysicalReferences, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperReferences, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.RetainedMovingPhysicalReferences, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperReferences, "inductive"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.RetainedMovingPhysicalReferences.mk, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperReferences, "constructor"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.retainedMovingPhysicalReferences, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperReferences, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhysicalReferences, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperReferences, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.paperPhysicalReferences, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperReferences, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.nonempty_paperPhysicalReferences, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperReferences, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.reference_centre_in_phaseDomain, `JainFirst.Unconditional.ContinuationPhysicalPhase.PhysicalPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.reference_physicalPhase_at_centre, `JainFirst.Unconditional.ContinuationPhysicalPhase.PhysicalPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.reference_physicalPhase_continuous_near_centre, `JainFirst.Unconditional.ContinuationPhysicalPhase.PhysicalPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.physicalPhase_pullback_of_reference_tube, `JainFirst.Unconditional.ContinuationPhysicalPhase.PhysicalPullback, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.neckRayInclusion, `JainFirst.Unconditional.ContinuationPhysicalPhase.Ray, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.continuous_neckRayInclusion, `JainFirst.Unconditional.ContinuationPhysicalPhase.Ray, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.ClockIndependentDisplacementReadout, `JainFirst.Unconditional.ContinuationPhysicalPhase.Readout, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.clockIndependentDisplacementReadout_retracted, `JainFirst.Unconditional.ContinuationPhysicalPhase.Readout, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.clockIndependentDisplacementReadout_of_base, `JainFirst.Unconditional.ContinuationPhysicalPhase.Readout, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.componentPhaseWindow, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.isOpen_componentPhaseWindow, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.componentPhaseWindow_subset_openStrip, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.componentPhaseWindow_negative_plateau, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.componentPhaseWindow_positive_plateau, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_nonstationary_component_phase_window, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_normalized_shifted_reference_component_test, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.referencePhaseCovector, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.referencePhaseCovector_apply, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.tsupport_referencePhaseCovector_subset, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.hasCompactSupport_referencePhaseCovector, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.contMDiffOn_referencePhaseCovector, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_smooth_normalized_shifted_reference_component_test, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceComponentTest, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.referenceTubeAmbientLeftInverse_frame, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceCovector, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.referenceTubeAmbientLeftInverse_frame_of_centre, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceCovector, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.contMDiffOn_reference_covector, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceCovector, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.contMDiffOn_cutoff_reference_covector, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceCovector, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.hasCompactSupport_cutoff_reference_covector, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceCovector, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.referenceTubeAmbientVertical, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.contDiffOn_referenceTubeAmbientVertical, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.referenceTubeAmbientVertical_apply, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.referenceTubeAmbientVertical_injective, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.contDiffOn_reference_longitudinal, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.contDiffOn_shifted_reference_longitudinal, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferenceFrame, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalReferencePhase, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase, "inductive"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalReferencePhase.mk, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase, "constructor"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalReferencePhase.domain, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalReferencePhase.phase, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalReferencePhase.domain_open, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalReferencePhase.phase_continuous, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalReferencePhase.centre_tube, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalReferencePhase.centre_mem, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalReferencePhase.phase_zero, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalReferencePhase.covector_compact_interior, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalReferencePhase.covector_normalized, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalReferencePhase.functional, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalReferencePhase.functional_nonzero, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalReferencePhase.functional_surjective, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalReferencePhase.kernel_closed_codim_one, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalReferencePhase.pullback, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalReferencePhase.continuous_pulled_functional, `JainFirst.Unconditional.ContinuationPhysicalPhase.ReferencePhase, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.norm_rotation_tangentFromModel, `JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.rotationModelRead, `JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.rotationModelRead_raw, `JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.rotationModelComparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.rotationModelRead_comparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.ambient_rotationModelComparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.ambient_rotationModelComparison_of_ratio, `JainFirst.Unconditional.ContinuationPhysicalPhase.RotationAlignment, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_interior_source_probe, `JainFirst.Unconditional.ContinuationPhysicalPhase.SourceProbes, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_small_interior_source_probes, `JainFirst.Unconditional.ContinuationPhysicalPhase.SourceProbes, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_small_transported_source_probes, `JainFirst.Unconditional.ContinuationPhysicalPhase.SourceProbes, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.hasLocalGaugeNativeC1_to_nativeC0, `JainFirst.Unconditional.ContinuationPhysicalPhase.EquationPredecessor, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.retainedCompactIsContinuous_phasePredecessor, `JainFirst.Unconditional.ContinuationPhysicalPhase.EquationPredecessor, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.retainedMovingIsContinuous_phasePredecessor, `JainFirst.Unconditional.ContinuationPhysicalPhase.EquationPredecessor, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.paperRetainedIsContinuous_phasePredecessor, `JainFirst.Unconditional.ContinuationPhysicalPhase.EquationPredecessor, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.equationRetainedPaperPhaseContract, `JainFirst.Unconditional.ContinuationPhysicalPhase.EquationPredecessor, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.nonempty_equationRetainedPaperPhaseContract, `JainFirst.Unconditional.ContinuationPhysicalPhase.EquationPredecessor, "theorem"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.equationRetainedPaperBoundaryTraces, `JainFirst.Unconditional.ContinuationPhysicalPhase.EquationPredecessor, "definition"),
    (`JainFirst.Unconditional.ContinuationPhysicalPhase.exists_normalized_componentPhaseTest, `JainFirst.Unconditional.ContinuationPhysicalPhase.ComponentTest, "theorem")]
  unless owners.size == 34 && required.size == 265 do
    throwError "Continuation physical-phase implementation/public-head inventory changed"
  let contractDefinitions : Array Name := #[`JainFirst.Unconditional.ContinuationPhysicalPhase.negativeEndPoint, `JainFirst.Unconditional.ContinuationPhysicalPhase.positiveEndPoint, `JainFirst.Unconditional.ContinuationPhysicalPhase.negativeEndSquare, `JainFirst.Unconditional.ContinuationPhysicalPhase.positiveEndSquare, `JainFirst.Unconditional.ContinuationPhysicalPhase.negativeEndComparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.positiveEndComparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase.comparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase.functional, `JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase.slice, `JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase.comparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase.functional, `JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase.slice, `JainFirst.Unconditional.ContinuationPhysicalPhase.movingSphereModel, `JainFirst.Unconditional.ContinuationPhysicalPhase.movingFibreReindex, `JainFirst.Unconditional.ContinuationPhysicalPhase.movingSphereLift, `JainFirst.Unconditional.ContinuationPhysicalPhase.negativeMovingSphereComparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.negativeMovingEndComparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.positiveMovingSphereComparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.positiveMovingEndComparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.movingContinuityBaseNormedGroup, `JainFirst.Unconditional.ContinuationPhysicalPhase.movingContinuityBaseNormedSpace, `JainFirst.Unconditional.ContinuationPhysicalPhase.movingContinuityFeatureNormedSpace, `JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeMovingPhase.alignment, `JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeMovingPhase.functional, `JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveMovingPhase.alignment, `JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveMovingPhase.functional, `JainFirst.Unconditional.ContinuationPhysicalPhase.HasLocalGaugeNativeC0, `JainFirst.Unconditional.ContinuationPhysicalPhase.nativeGaugeParameterInclusion, `JainFirst.Unconditional.ContinuationPhysicalPhase.HasOriginalNativeGauges, `JainFirst.Unconditional.ContinuationPhysicalPhase.SameOriginalGaugePhaseContinuity, `JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeCompactPhase.toOriginalPhysicalPhaseSlice, `JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveCompactPhase.toOriginalPhysicalPhaseSlice, `JainFirst.Unconditional.ContinuationPhysicalPhase.NegativeMovingPhase.toOriginalPhysicalPhaseSlice, `JainFirst.Unconditional.ContinuationPhysicalPhase.PositiveMovingPhase.toOriginalPhysicalPhaseSlice, `JainFirst.Unconditional.ContinuationPhysicalPhase.RetainedCompactPhasePredecessor, `JainFirst.Unconditional.ContinuationPhysicalPhase.retainedCompactPhaseContract, `JainFirst.Unconditional.ContinuationPhysicalPhase.RetainedMovingPhasePredecessor, `JainFirst.Unconditional.ContinuationPhysicalPhase.retainedMovingPhaseContract, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhasePredecessor, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract, `JainFirst.Unconditional.ContinuationPhysicalPhase.paperPhaseContract, `JainFirst.Unconditional.ContinuationPhysicalPhase.retainedCompactPhysicalReferences, `JainFirst.Unconditional.ContinuationPhysicalPhase.retainedMovingPhysicalReferences, `JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhysicalReferences, `JainFirst.Unconditional.ContinuationPhysicalPhase.paperPhysicalReferences, `JainFirst.Unconditional.ContinuationPhysicalPhase.neckRayInclusion, `JainFirst.Unconditional.ContinuationPhysicalPhase.ClockIndependentDisplacementReadout, `JainFirst.Unconditional.ContinuationPhysicalPhase.componentPhaseWindow, `JainFirst.Unconditional.ContinuationPhysicalPhase.referencePhaseCovector, `JainFirst.Unconditional.ContinuationPhysicalPhase.referenceTubeAmbientVertical, `JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalReferencePhase.domain, `JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalReferencePhase.phase, `JainFirst.Unconditional.ContinuationPhysicalPhase.OriginalReferencePhase.functional, `JainFirst.Unconditional.ContinuationPhysicalPhase.rotationModelRead, `JainFirst.Unconditional.ContinuationPhysicalPhase.rotationModelComparison, `JainFirst.Unconditional.ContinuationPhysicalPhase.equationRetainedPaperPhaseContract, `JainFirst.Unconditional.ContinuationPhysicalPhase.equationRetainedPaperBoundaryTraces]
  for contractName in contractDefinitions do
    unless required.any (fun row ↦ row.1 == contractName && row.2.2 == "definition") do
      throwError m!"Continuation physical-phase contract definition is absent from required inventory: {contractName}"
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
      throwError m!"Duplicate continuation-physical-phase implementation owner: {owner}"
    seenOwners := seenOwners.push owner
    unless fullEnv.header.moduleNames.contains owner do
      throwError m!"Missing continuation-physical-phase implementation owner: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.isExported) do
      throwError m!"Continuation-physical-phase owner must be a direct public import: {owner}"
    unless env.imports.any (fun imp ↦ imp.module == owner && imp.importAll) do
      throwError m!"Continuation-physical-phase owner must be a direct import-all: {owner}"
    unless required.any (fun row ↦ row.2.1 == owner) do
      throwError m!"Continuation-physical-phase owner lacks required public heads: {owner}"
  for imp in env.imports do
    if imp.module.toString.startsWith "JainFirst.Unconditional.ContinuationPhysicalPhase." then
      unless owners.contains imp.module do
        throwError m!"Imported continuation-physical-phase source missing from origin inventory: {imp.module}"
  let mut seenRequired : Array Name := #[]
  for (name, owner, expectedKind) in required do
    if seenRequired.contains name then
      throwError m!"Duplicate continuation-physical-phase required public head: {name}"
    seenRequired := seenRequired.push name
    unless owners.contains owner do
      throwError m!"Required continuation-physical-phase head has an unknown owner: {name}"
    unless fullEnv.contains name && publicEnv.contains name do
      throwError m!"Missing or non-exported continuation-physical-phase public head: {name}"
    if isPrivateName name then
      throwError m!"Required continuation-physical-phase public head is private: {name}"
    match fullEnv.getModuleIdxFor? name with
    | none => throwError m!"Required continuation-physical-phase head has no actual owner: {name}"
    | some idx =>
      unless fullEnv.header.moduleNames[idx.toNat]! == owner do
        throwError m!"Required continuation-physical-phase head has the wrong actual owner: {name}"
    match fullEnv.find? name with
    | none => throwError m!"Required continuation-physical-phase head is absent: {name}"
    | some info =>
      unless kindOf info == expectedKind do
        throwError m!"Required continuation-physical-phase head has the wrong declaration kind: {name}"
      if info.type.hasMVar || info.type.hasFVar || info.type.hasLooseBVars then
        throwError m!"Required continuation-physical-phase head has an open elaborated type: {name}"
      let renderedType ← liftTermElabM do
        -- Keep readable notation, but print every proof term and binder type.
        -- Reject any remaining finite-budget omission below.
        withOptions (fun opts =>
          let opts := opts.setBool `pp.deepTerms true
          let opts := opts.set `pp.maxSteps (1000000 : Nat)
          let opts := opts.setBool `pp.proofs true
          let opts := opts.setBool `pp.funBinderTypes true
          opts.setBool `pp.letVarTypes true) do
          return (← Meta.ppExpr info.type).pretty (width := 1000000)
      if renderedType.contains '⋯' then
        throwError m!"Incomplete continuation-physical-phase public type rendering: {name}"
      let row := Json.mkObj [
        ("name", toJson name.toString),
        ("module", toJson owner.toString),
        ("kind", toJson expectedKind),
        ("level_parameters", toJson (info.levelParams.map Name.toString)),
        ("type_fingerprint", toJson ((hash info.type).toNat)),
        ("type", toJson renderedType)]
      logInfo m!"CONTINUATION_PHYSICAL_PHASE_PUBLIC {row.compress}"
      if contractDefinitions.contains name then
        let .defnInfo declaration := info
          | throwError m!"Continuation physical-phase contract head is not a definition: {name}"
        if declaration.value.hasMVar || declaration.value.hasFVar ||
            declaration.value.hasLooseBVars then
          throwError m!"Continuation physical-phase contract definition has an open body: {name}"
        let renderedBody ← liftTermElabM do
          withOptions (fun opts =>
              let opts := opts.setBool `pp.deepTerms true
              let opts := opts.set `pp.maxSteps (1000000 : Nat)
              let opts := opts.setBool `pp.proofs true
              let opts := opts.setBool `pp.funBinderTypes true
              opts.setBool `pp.letVarTypes true) do
            return (← Meta.ppExpr declaration.value).pretty (width := 1000000)
        if renderedBody.contains '⋯' then
          throwError m!"Incomplete continuation physical-phase contract body rendering: {name}"
        let contractRow := Json.mkObj [
          ("name", toJson name.toString),
          ("module", toJson owner.toString),
          ("body_fingerprint", toJson ((hash declaration.value).toNat)),
          ("body", toJson renderedBody)]
        logInfo m!"CONTINUATION_PHYSICAL_PHASE_CONTRACT {contractRow.compress}"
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
      throwError m!"Continuation-physical-phase actual-origin inventory is empty: {owner}"
    let mut moduleAxioms : Array Name := #[]
    for name in names do
      if allNames.contains name then
        throwError m!"Continuation-physical-phase actual-origin declaration counted twice: {name}"
      allNames := allNames.push name
      let axioms ← collectAxioms name
      for axiomName in axioms do
        unless allowed.contains axiomName do
          throwError m!"Unexpected recursive continuation-physical-phase axiom in {name}: {axiomName}"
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
      logInfo m!"CONTINUATION_PHYSICAL_PHASE_AXIOMS {row.compress}"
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
      ("required_constructors", toJson ((moduleRequired.filter (fun row ↦ row.2.2 == "constructor")).size)),
      ("distinct_axioms", toJson ((moduleAxioms.qsort Name.quickLt).map Name.toString))]
    logInfo m!"CONTINUATION_PHYSICAL_PHASE_ORIGIN {summary.compress}"
  let summary := Json.mkObj [
    ("modules", toJson owners.size),
    ("declarations", toJson allNames.size),
    ("private", toJson ((allNames.filter isPrivateName).size)),
    ("exported", toJson ((allNames.filter publicEnv.contains).size)),
    ("required_public", toJson required.size),
    ("required_theorems", toJson ((required.filter (fun row ↦ row.2.2 == "theorem")).size)),
    ("required_definitions", toJson ((required.filter (fun row ↦ row.2.2 == "definition")).size)),
    ("required_inductives", toJson ((required.filter (fun row ↦ row.2.2 == "inductive")).size)),
    ("required_constructors", toJson ((required.filter (fun row ↦ row.2.2 == "constructor")).size)),
    ("allowed_axioms", toJson (allowed.map Name.toString)),
    ("distinct_axioms", toJson ((observedAxioms.qsort Name.quickLt).map Name.toString))]
  logInfo m!"CONTINUATION_PHYSICAL_PHASE_TOTAL {summary.compress}"
