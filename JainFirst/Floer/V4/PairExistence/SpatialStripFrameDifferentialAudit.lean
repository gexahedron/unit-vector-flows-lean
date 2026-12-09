module

import JainFirst.Analysis.SpatialChartMixedDifferential
import JainFirst.Analysis.SpatialChartCRDifferential
import JainFirst.Analysis.SpatialChartHamiltonianDifferential
import JainFirst.Native.StripAnalysis.SpatialStripCRFrameTransition
import JainFirst.Floer.V4.PairExistence.SpatialStripFirstChainRule
import JainFirst.Floer.V4.PairExistence.SpatialTubeFrameTransition
import JainFirst.Floer.V4.PairExistence.SpatialStripGeometricSection
import JainFirst.Floer.V4.PairExistence.StripHamiltonianResidualCovariance

/-!
# Axiom audit for the actual spatial strip frame differentials
-/

/--
info: 'JainFirst.Analysis.chart_mixed_fderiv_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Analysis.chart_mixed_fderiv_eq

/--
info: 'JainFirst.Analysis.fderiv_spatialChartCRResidual_in_frame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Analysis.fderiv_spatialChartCRResidual_in_frame

/--
info: 'JainFirst.Analysis.fderiv_spatialChartCRResidual_in_inverseFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Analysis.fderiv_spatialChartCRResidual_in_inverseFrame

/--
info: 'JainFirst.Analysis.fderiv_spatialChartPerturbedCRResidual_in_frame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Analysis.fderiv_spatialChartPerturbedCRResidual_in_frame

/--
info: 'JainFirst.Native.StripAnalysis.fderiv_spatialStripCRResidual_eq_pullbackZerothOrder' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Native.StripAnalysis.fderiv_spatialStripCRResidual_eq_pullbackZerothOrder

/--
info: 'JainFirst.NativeInterface.V2.SpatialStripTube.frame_stripResidual_eq_pairCoefficients' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.frame_stripResidual_eq_pairCoefficients

/--
info: 'JainFirst.NativeInterface.V2.SpatialStripTube.chartFibreFDeriv_coordinateTube_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.chartFibreFDeriv_coordinateTube_eq

/--
info: 'JainFirst.NativeInterface.V2.SpatialStripTube.geometricResidualInFrame_eq_coordinateTube' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.geometricResidualInFrame_eq_coordinateTube

/--
info: 'JainFirst.NativeInterface.V2.SpatialStripTube.fderiv_geometricResidualInFrame_eq_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.fderiv_geometricResidualInFrame_eq_pullback

/--
info: 'JainFirst.NativeInterface.V2.SpatialStripTube.pairZerothResidualInFrame_eq_zero_of_strip' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.pairZerothResidualInFrame_eq_zero_of_strip

/--
info: 'JainFirst.NativeInterface.V2.SpatialStripTube.frame_stripResidual_eq_featureCoefficients' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.frame_stripResidual_eq_featureCoefficients

/--
info: 'JainFirst.NativeInterface.V2.SpatialStripTube.spatialSectionChart_realized_of_pairCoefficients' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.spatialSectionChart_realized_of_pairCoefficients

/--
info: 'JainFirst.Floer.V4.chordFlow_forward_derivatives_of_germ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Floer.V4.chordFlow_forward_derivatives_of_germ

/--
info: 'JainFirst.Floer.V4.chordFlow_forward_residual_of_germ' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Floer.V4.chordFlow_forward_residual_of_germ
