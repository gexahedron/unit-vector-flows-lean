module

import JainFirst.Native.StripAnalysis.StripRelativeSmoothing
import JainFirst.Native.StripAnalysis.StripDetOneGauge
import JainFirst.Native.StripAnalysis.StripCircleAngle
import JainFirst.Native.StripAnalysis.StripPlaneProjection
import JainFirst.Native.StripAnalysis.StripContinuousPlaneFrame
import JainFirst.Native.StripAnalysis.StripSmoothPlaneFrame
import JainFirst.Native.StripAnalysis.StripAxisCompactification
import JainFirst.Native.StripAnalysis.StripProjectedEndFrame
import JainFirst.Native.StripAnalysis.StripTransverseDiagonalGraph
import JainFirst.Native.StripAnalysis.StripCompatibleComplexCoordinates
import JainFirst.Native.StripAnalysis.StripDiagonalMatrixGauge
import JainFirst.Native.StripAnalysis.StripDiagonalAngleGauge
import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialLimitingFrame

/-! Axiom checks for the exact boundary-frame and scalar diagonal constructions. -/

/-- info: 'JainFirst.Native.StripAnalysis.exists_contDiff_mapsTo_open_eqOn_of_compactRange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_contDiff_mapsTo_open_eqOn_of_compactRange

/-- info: 'JainFirst.Native.StripAnalysis.exists_smooth_stripGauge_of_det_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_smooth_stripGauge_of_det_one

/-- info: 'JainFirst.Native.StripAnalysis.contDiff_of_circle_exp_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.contDiff_of_circle_exp_eq

/-- info: 'JainFirst.Native.StripAnalysis.exists_bounded_contDiff_circle_angle_of_plateau' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_bounded_contDiff_circle_angle_of_plateau

/-- info: 'JainFirst.Native.StripAnalysis.contDiff_starProjection_of_spanning' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.contDiff_starProjection_of_spanning

/-- info: 'JainFirst.Native.StripAnalysis.exists_continuous_projection_frame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_continuous_projection_frame

/-- info: 'JainFirst.Native.StripAnalysis.exists_contDiff_projection_frame_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_contDiff_projection_frame_eqOn

/-- info: 'JainFirst.Native.StripAnalysis.exists_stripAxisCompactification' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_stripAxisCompactification

/-- info: 'JainFirst.Native.StripAnalysis.exists_contDiff_projection_frame_projected_ends' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_contDiff_projection_frame_projected_ends

/-- info: 'JainFirst.Native.StripAnalysis.lagrangian_map_complex_eq_orthogonal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.lagrangian_map_complex_eq_orthogonal

/-- info: 'JainFirst.Native.StripAnalysis.exists_transverse_lagrangian_diagonal_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_transverse_lagrangian_diagonal_graph

/-- info: 'JainFirst.Native.StripAnalysis.exists_compatible_euclidean_complex_equiv' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_compatible_euclidean_complex_equiv

/-- info: 'JainFirst.Native.StripAnalysis.exists_smooth_stripGauge_diagonalize_unitary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_smooth_stripGauge_diagonalize_unitary

/-- info: 'JainFirst.Native.StripAnalysis.exists_smooth_stripGauge_diagonalAngles' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_smooth_stripGauge_diagonalAngles

/-- info: 'JainFirst.Floer.V4.roundGraphRotationChartEquiv_center_intertwines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.roundGraphRotationChartEquiv_center_intertwines

/-- info: 'JainFirst.Floer.V4.exists_roundGraphSpatial_limitingFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphSpatial_limitingFrame
