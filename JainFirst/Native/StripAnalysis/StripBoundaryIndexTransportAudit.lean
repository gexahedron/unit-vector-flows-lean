module

public import JainFirst.Native.StripAnalysis.StripPlaneProjectionTails
public import JainFirst.Native.StripAnalysis.StripConstantGaugeIndex
public import JainFirst.Native.StripAnalysis.StripMatrixOperators
public import JainFirst.Native.StripAnalysis.StripGaugeBounds
public import JainFirst.Native.StripAnalysis.StripMatrixGaugeIndex
public import JainFirst.Native.StripAnalysis.StripBoundaryPairSign
public import JainFirst.Native.StripAnalysis.StripEndEigenvalueGap
public import JainFirst.Native.StripAnalysis.StripLagrangianProjectionTransition
public import JainFirst.Native.StripAnalysis.StripEdgeGauge
public import JainFirst.Native.StripAnalysis.StripUnitaryBoundaryIndex
public import JainFirst.Native.StripAnalysis.StripProjectionTransitionProfile
public import JainFirst.Native.StripAnalysis.StripUnitaryPlaneFrame
public import JainFirst.Native.StripAnalysis.StripProjectorLimit
public import JainFirst.Native.StripAnalysis.StripLagrangianEdgeCorrection
public import JainFirst.Native.StripAnalysis.StripAxialGaugeBounds
public import JainFirst.Native.StripAnalysis.StripAxialMatrixGauge
public import JainFirst.Native.StripAnalysis.StripEigenmodeWeightGap
public import JainFirst.Native.StripAnalysis.StripMatrixEndTransversality
public import JainFirst.Native.StripAnalysis.StripPlaneProjectionTransport

/-! Public axiom checks for exact strip endpoint modes, projection gauges, and diagonal index transport. -/

/-- info: 'JainFirst.Native.StripAnalysis.hasDerivAt_closedStrip_horizontal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.hasDerivAt_closedStrip_horizontal

/-- info: 'JainFirst.Native.StripAnalysis.exists_stripPlaneProjection_tail_C1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_stripPlaneProjection_tail_C1

/-- info: 'JainFirst.Native.StripAnalysis.isLagrangian_range_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.isLagrangian_range_of_tendsto

/-- info: 'JainFirst.Native.StripAnalysis.fredholm_index_stripConstantPrincipal_of_decayingGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.fredholm_index_stripConstantPrincipal_of_decayingGauge

/-- info: 'JainFirst.Native.StripAnalysis.stripMatrixOperator_isInvertible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripMatrixOperator_isInvertible

/-- info: 'JainFirst.Native.StripAnalysis.contDiff_stripMatrixOperator_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.contDiff_stripMatrixOperator_inverse

/-- info: 'JainFirst.Native.StripAnalysis.exists_strip_exp_derivative_of_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_strip_exp_derivative_of_plateau

/-- info: 'JainFirst.Native.StripAnalysis.fredholm_index_stripConstantPrincipal_of_plateau_matrixGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.fredholm_index_stripConstantPrincipal_of_plateau_matrixGauge

/-- info: 'JainFirst.Native.StripAnalysis.det_stripBoundaryPairMatrix_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.det_stripBoundaryPairMatrix_mul

/-- info: 'JainFirst.Native.StripAnalysis.det_stripBoundaryPairMatrix_diagonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.det_stripBoundaryPairMatrix_diagonal

/-- info: 'JainFirst.Native.StripAnalysis.le_abs_eigenvalue_of_spectralGapRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.le_abs_eigenvalue_of_spectralGapRealization

/-- info: 'JainFirst.Native.StripAnalysis.stripProjectionTransition_intertwines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripProjectionTransition_intertwines

/-- info: 'JainFirst.Native.StripAnalysis.isLagrangian_map_projectionBlend' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.isLagrangian_map_projectionBlend

/-- info: 'JainFirst.Native.StripAnalysis.exists_stripEdgeGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_stripEdgeGauge

/-- info: 'JainFirst.Native.StripAnalysis.fredholm_index_stripMatrixUpperPlanes_of_weight_gap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.fredholm_index_stripMatrixUpperPlanes_of_weight_gap

/-- info: 'JainFirst.Native.StripAnalysis.norm_stripProjectionTransition_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.norm_stripProjectionTransition_sub_one_le

/-- info: 'JainFirst.Native.StripAnalysis.norm_deriv_stripProjectionTransition_sub_one_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.norm_deriv_stripProjectionTransition_sub_one_le

/-- info: 'JainFirst.Native.StripAnalysis.realImage_eq_span_columns' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.realImage_eq_span_columns

/-- info: 'JainFirst.Native.StripAnalysis.exists_smooth_unitary_of_realPlaneFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_smooth_unitary_of_realPlaneFrame

/-- info: 'JainFirst.Native.StripAnalysis.isLagrangian_of_starProjection_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.isLagrangian_of_starProjection_tendsto

/-- info: 'JainFirst.Native.StripAnalysis.exists_compactified_plane_projection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_compactified_plane_projection

/-- info: 'JainFirst.Native.StripAnalysis.exists_stripLagrangian_edgeCorrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_stripLagrangian_edgeCorrection

/-- info: 'JainFirst.Native.StripAnalysis.exists_strip_exp_derivative_of_two_plateaux' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_strip_exp_derivative_of_two_plateaux

/-- info: 'JainFirst.Native.StripAnalysis.fredholm_index_stripConstantPrincipal_of_axialMatrixGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.fredholm_index_stripConstantPrincipal_of_axialMatrixGauge

/-- info: 'JainFirst.Native.StripAnalysis.exists_stripConstantPrincipal_kernel_of_transverseMode' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_stripConstantPrincipal_kernel_of_transverseMode

/-- info: 'JainFirst.Native.StripAnalysis.le_abs_transverseEigenvalue_of_strip_invertible_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.le_abs_transverseEigenvalue_of_strip_invertible_weights

/-- info: 'JainFirst.Native.StripAnalysis.det_imaginary_ne_zero_of_disjoint_unitary_realImage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.det_imaginary_ne_zero_of_disjoint_unitary_realImage

/-- info: 'JainFirst.Native.StripAnalysis.imag_transpose_mul_real_of_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.imag_transpose_mul_real_of_unitary

/-- info: 'JainFirst.Native.StripAnalysis.isSymm_real_mul_inv_imag_of_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.isSymm_real_mul_inv_imag_of_unitary

/-- info: 'JainFirst.Native.StripAnalysis.exists_transportedPlaneProjection_tail_C1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_transportedPlaneProjection_tail_C1
