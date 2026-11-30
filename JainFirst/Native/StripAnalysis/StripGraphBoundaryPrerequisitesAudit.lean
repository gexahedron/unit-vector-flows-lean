module

public import JainFirst.Native.StripAnalysis.StripConstantFibreIndex
public import JainFirst.Native.StripAnalysis.StripDiagonalEndMode
public import JainFirst.Native.StripAnalysis.StripPlateauPlaneFrame
public import JainFirst.Native.StripAnalysis.StripPlateauUnitaryFrame
public import JainFirst.Native.StripAnalysis.StripRealOrthogonalGauge
public import JainFirst.Native.StripAnalysis.StripBoundarySignParity
public import JainFirst.Native.StripAnalysis.StripFrozenBoundaryIndex
public import JainFirst.Native.StripAnalysis.StripUnitaryEndFactor
public import JainFirst.Native.StripAnalysis.StripOrientedUnitaryEnd
public import JainFirst.Native.StripAnalysis.StripUnitaryEndDeterminant
public import JainFirst.Native.StripAnalysis.StripProjectorTailC1
public import JainFirst.Native.StripAnalysis.StripUnitaryBoundaryPairing
public import JainFirst.Native.StripAnalysis.StripBoundaryFrameCompactification
public import JainFirst.Native.StripAnalysis.StripSymplecticBoundaryDeterminant
public import JainFirst.Native.StripAnalysis.StripFrameDeterminantComparison
public import JainFirst.Floer.V4.PairExistence.RoundGraphRotationInverseDifferentiable
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialProjectionEnd
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialProjectorEnds
public import JainFirst.Floer.V4.PairExistence.FiniteProductOrientation
public import JainFirst.Floer.V4.PairExistence.GraphBraneProductOrientation
public import JainFirst.Floer.V4.PairExistence.OrientedPathFrame
public import JainFirst.Floer.V4.PairExistence.StripCompactBraneFrame
public import JainFirst.Floer.V4.PairExistence.StripTransportConstantEnd
public import JainFirst.Floer.V4.PairExistence.RoundGraphUntwistedFrameRaw

/-! Axiom checks for the genuine chord projectors, transverse end models, and continuous oriented boundary frames. -/

/-- info: 'JainFirst.Native.StripAnalysis.stripConstantPrincipal_properties_of_constantFibreEquiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripConstantPrincipal_properties_of_constantFibreEquiv

/-- info: 'JainFirst.Native.StripAnalysis.stripDiagonalEndMode_eigen' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripDiagonalEndMode_eigen

/-- info: 'JainFirst.Native.StripAnalysis.stripDiagonalEndMode_boundary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripDiagonalEndMode_boundary

/-- info: 'JainFirst.Native.StripAnalysis.le_abs_stripDiagonalEndMode_of_strip_invertible_weights' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.le_abs_stripDiagonalEndMode_of_strip_invertible_weights

/-- info: 'JainFirst.Native.StripAnalysis.exists_contDiff_stripPlaneFrame_of_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_contDiff_stripPlaneFrame_of_plateau

/-- info: 'JainFirst.Native.StripAnalysis.exists_stripUnitaryFrames_of_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_stripUnitaryFrames_of_plateau

/-- info: 'JainFirst.Native.StripAnalysis.exists_stripOrthogonal_det_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_stripOrthogonal_det_correction

/-- info: 'JainFirst.Native.StripAnalysis.exists_smooth_stripOrthogonal_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_smooth_stripOrthogonal_plateau

/-- info: 'JainFirst.Native.StripAnalysis.index_parity_eq_orientedIntersectionDegree_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.index_parity_eq_orientedIntersectionDegree_sub

/-- info: 'JainFirst.Native.StripAnalysis.exists_fredholm_stripFrozenBoundary_index' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_fredholm_stripFrozenBoundary_index

/-- info: 'JainFirst.Native.StripAnalysis.exists_fredholm_stripFrozenBoundary_index_with_asymptoticGauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_fredholm_stripFrozenBoundary_index_with_asymptoticGauge

/-- info: 'JainFirst.Native.StripAnalysis.exists_stripUnitaryEnd_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_stripUnitaryEnd_factor

/-- info: 'JainFirst.Native.StripAnalysis.exists_stripUnitaryEnd_oriented_factor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_stripUnitaryEnd_oriented_factor

/-- info: 'JainFirst.Native.StripAnalysis.det_stripBoundaryPairMatrix_one_left' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.det_stripBoundaryPairMatrix_one_left

/-- info: 'JainFirst.Native.StripAnalysis.det_imaginary_of_oriented_stripUnitaryEnd' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.det_imaginary_of_oriented_stripUnitaryEnd

/-- info: 'JainFirst.Native.StripAnalysis.stripUnitaryEnd_oriented_product_pos_iff' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripUnitaryEnd_oriented_product_pos_iff

/-- info: 'JainFirst.Native.StripAnalysis.map_imaginary_stripUnitaryRelative_eq_symplecticPairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.map_imaginary_stripUnitaryRelative_eq_symplecticPairing

/-- info: 'JainFirst.Native.StripAnalysis.exists_compactified_stripBoundaryFrame_of_gauge' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_compactified_stripBoundaryFrame_of_gauge

/-- info: 'JainFirst.Native.StripAnalysis.det_symplecticBoundaryPairingMatrix_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.det_symplecticBoundaryPairingMatrix_ne_zero

/-- info: 'JainFirst.Native.StripAnalysis.continuous_det_stripFrameChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.continuous_det_stripFrameChange

/-- info: 'JainFirst.Native.StripAnalysis.mul_pos_of_continuous_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.mul_pos_of_continuous_ne_zero

/-- info: 'JainFirst.Native.StripAnalysis.det_symplecticBoundaryPairingMatrix_comp' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.det_symplecticBoundaryPairingMatrix_comp

/-- info: 'JainFirst.Native.StripAnalysis.stripFrame_range_eq_of_dense' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripFrame_range_eq_of_dense

/-- info: 'JainFirst.Floer.V4.differentiableWithinAt_roundGraphRotationChartField_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.differentiableWithinAt_roundGraphRotationChartField_inverse

/-- info: 'JainFirst.Floer.V4.roundGraphSpatialLimitPlaneIn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphSpatialLimitPlaneIn

/-- info: 'JainFirst.Floer.V4.exists_roundGraphSpatial_projection_end_C1' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphSpatial_projection_end_C1

/-- info: 'JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_spatialProjectorEnds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphRelativePair_uniform_spatialProjectorEnds

/-- info: 'JainFirst.Floer.V4.finProductManifoldOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.finProductManifoldOrientation

/-- info: 'JainFirst.Floer.V4.fintypeProductManifoldOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.fintypeProductManifoldOrientation

/-- info: 'JainFirst.Floer.V4.graphBraneProductOrientation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.graphBraneProductOrientation

/-- info: 'JainFirst.Floer.V4.exists_continuous_oriented_bundleFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_continuous_oriented_bundleFrame

/-- info: 'JainFirst.Floer.V4.exists_oriented_compact_stripBraneFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_oriented_compact_stripBraneFrame

/-- info: 'JainFirst.Floer.V4.stripProductTransport_rotations_const_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.stripProductTransport_rotations_const_end

/-- info: 'JainFirst.Floer.V4.stripProductTransport_tangentFromModel_const_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.stripProductTransport_tangentFromModel_const_end

/-- info: 'JainFirst.Floer.V4.injective_sphereProductInclusion_mfderiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.injective_sphereProductInclusion_mfderiv

/-- info: 'JainFirst.Floer.V4.continuous_roundGraphUntwistedFrameRaw' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.continuous_roundGraphUntwistedFrameRaw
