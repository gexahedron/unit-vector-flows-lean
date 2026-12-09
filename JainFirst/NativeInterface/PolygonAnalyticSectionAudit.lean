module

public import JainFirst.NativeInterface.PolygonSpatialSection
public import JainFirst.NativeInterface.PolygonTubeResidual
public import JainFirst.NativeInterface.PolygonTransportedEndZero
public import JainFirst.NativeInterface.PolygonRawDiscUnbounded
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonTubeCoordinates
public import JainFirst.Floer.V4.PolygonCharts.AffineEndInverse
public import JainFirst.Floer.V4.PolygonCharts.CollarLengthClip

/-! Axiom guards for the literal polygon section, source collars and graph fibre formula. -/

/-- info: 'JainFirst.Analysis.mfderiv_fibreGraph_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.mfderiv_fibreGraph_apply

/-- info: 'JainFirst.NativeInterface.polygonSpatialSection_surface_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygonSpatialSection_surface_ae

/-- info: 'JainFirst.NativeInterface.contDiffOn_polygonSpatialSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.contDiffOn_polygonSpatialSection

/-- info: 'JainFirst.Floer.FloerGeometry.residualAlong_endChart_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.FloerGeometry.residualAlong_endChart_eq

/-- info: 'JainFirst.NativeInterface.cylindricalPolygonResidual_eq_referenceDerivative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.cylindricalPolygonResidual_eq_referenceDerivative

/-- info: 'JainFirst.NativeInterface.frame_cylindricalPolygonResidual_eq_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.frame_cylindricalPolygonResidual_eq_tube

/-- info: 'JainFirst.NativeInterface.cylindricalPolygonResidual_transport_reference_zero_end' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.cylindricalPolygonResidual_transport_reference_zero_end

/-- info: 'JainFirst.Floer.StripLikeEnd.pushInteriorTest_smooth_support' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.StripLikeEnd.pushInteriorTest_smooth_support

/-- info: 'JainFirst.NativeInterface.polygonEndJet_weightedTranslate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygonEndJet_weightedTranslate

/-- info: 'JainFirst.NativeInterface.abs_weightedJet_transverse_le_rawDiscDefect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.abs_weightedJet_transverse_le_rawDiscDefect

/-- info: 'JainFirst.NativeInterface.not_exists_bound_polygonRawDiscDefect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.not_exists_bound_polygonRawDiscDefect

/-- info: 'JainFirst.Floer.V4.graphPolygonFibreTube_mem_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.graphPolygonFibreTube_mem_side

/-- info: 'JainFirst.Floer.V4.contDiff_graphPolygonAmbientTube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiff_graphPolygonAmbientTube

/-- info: 'JainFirst.Floer.V4.hasDerivAt_graphPolygonFibreTube_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.hasDerivAt_graphPolygonFibreTube_zero

/-- info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii.chartCoordinate_contDiffAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii.chartCoordinate_contDiffAt

/-- info: 'JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii.chart_chartCoordinate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.MarkedAffineSplice.AffineEndRadii.chart_chartCoordinate

/-- info: 'JainFirst.Floer.collarLengthClip_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.collarLengthClip_bounds
