module

import JainFirst.NativeInterface.PolygonMovingTube
import JainFirst.NativeInterface.PolygonSpatialDerivative
import JainFirst.NativeInterface.PolygonValueTubeFrame
import JainFirst.NativeInterface.PolygonTrace
import JainFirst.NativeInterface.PolygonValueDecay
import JainFirst.NativeInterface.PolygonReadoutBoundary

/-! Axiom guards for the literal weighted value, trace and moving tube. -/

/-- info: 'JainFirst.NativeInterface.polygonMeasure_lt_top_of_compact' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygonMeasure_lt_top_of_compact

/-- info: 'JainFirst.NativeInterface.exists_polygonWeightedWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.exists_polygonWeightedWindow

/-- info: 'JainFirst.NativeInterface.exists_enorm_le_disc_eLpNorm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.exists_enorm_le_disc_eLpNorm

/-- info: 'JainFirst.NativeInterface.exists_enorm_le_rectangle_eLpNorm_jet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.exists_enorm_le_rectangle_eLpNorm_jet

/-- info: 'JainFirst.NativeInterface.eLpNorm_polygonEndPairJet_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.eLpNorm_polygonEndPairJet_le

/-- info: 'JainFirst.NativeInterface.exists_enorm_le_polygonEnd_weightedJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.exists_enorm_le_polygonEnd_weightedJet

/-- info: 'JainFirst.NativeInterface.exists_polygonCompact_measureComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.exists_polygonCompact_measureComparison

/-- info: 'JainFirst.NativeInterface.exists_polygonCompact_pointwiseJetComparison' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.exists_polygonCompact_pointwiseJetComparison

/-- info: 'JainFirst.NativeInterface.exists_enorm_le_polygonCompact_weightedJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.exists_enorm_le_polygonCompact_weightedJet

/-- info: 'JainFirst.NativeInterface.exists_enorm_le_polygon_weightedJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.exists_enorm_le_polygon_weightedJet

/-- info: 'JainFirst.NativeInterface.denseRange_polygonRepresentedInclusion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.denseRange_polygonRepresentedInclusion

/-- info: 'JainFirst.NativeInterface.exists_polygonValueRepresentative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.exists_polygonValueRepresentative

/-- info: 'JainFirst.NativeInterface.polygonValueRepresentative_mem_plane' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygonValueRepresentative_mem_plane

/-- info: 'JainFirst.NativeInterface.exists_polygonValueRepresentative_end_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.exists_polygonValueRepresentative_end_bound

/-- info: 'JainFirst.NativeInterface.exists_polygonTraceRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.exists_polygonTraceRealization

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.tubularChartRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.tubularChartRealization

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.hasMFDerivAt_map_direction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.hasMFDerivAt_map_direction

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.contMDiffOn_frame_symm_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.contMDiffOn_frame_symm_apply

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.moving_tubularChartRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.moving_tubularChartRealization

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.moving_variationRealization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.moving_variationRealization

/-- info: 'JainFirst.NativeInterface.fderiv_polygonSpatialSection_surface_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.fderiv_polygonSpatialSection_surface_ae
