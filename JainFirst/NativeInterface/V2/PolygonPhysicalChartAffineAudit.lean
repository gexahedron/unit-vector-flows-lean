module

public import JainFirst.NativeInterface.V2.GraphPolygonInteriorRegularity
public import JainFirst.NativeInterface.V2.GraphPolygonCenteredCokernel
public import JainFirst.NativeInterface.PolygonBoundaryGraphChange
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonLocalTargetChart
public import JainFirst.NativeInterface.V2.HarmonicPolygonChartStructure
public import JainFirst.NativeInterface.PolygonAffineJointDerivative
public import JainFirst.NativeInterface.V2.BlockPolygonAffineWindow

/-! Axiom guards for actual local polygon coordinates and weighted analytic readbacks. -/

/-- info: 'JainFirst.NativeInterface.V2.graphPolygon_spatialSection_zero_smooth_interior' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.graphPolygon_spatialSection_zero_smooth_interior

/-- info: 'JainFirst.NativeInterface.V2.exists_graphPolygon_center_cokernel' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_graphPolygon_center_cokernel

/-- info: 'JainFirst.NativeInterface.contDiffOn_of_polygonBoundaryGraphChange' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.contDiffOn_of_polygonBoundaryGraphChange

/-- info: 'JainFirst.Floer.V4.contDiffOn_graphPolygonTargetChartRead' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.contDiffOn_graphPolygonTargetChartRead

/-- info: 'JainFirst.Floer.V4.fderiv_graphPolygonTargetChartRead_vertical' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.fderiv_graphPolygonTargetChartRead_vertical

/-- info: 'JainFirst.Floer.V4.exists_graphPolygonTargetChartInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_graphPolygonTargetChartInverse

/-- info: 'JainFirst.NativeInterface.V2.contDiffOn_harmonicPolygonChartStructure' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.contDiffOn_harmonicPolygonChartStructure

/-- info: 'JainFirst.NativeInterface.polygonAffineParameterSection_surface_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygonAffineParameterSection_surface_ae

/-- info: 'JainFirst.NativeInterface.hasFDerivAt_polygonAffineParameterSection_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.hasFDerivAt_polygonAffineParameterSection_joint

/-- info: 'JainFirst.NativeInterface.V2.exists_harmonicBlockAffineWeightedWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_harmonicBlockAffineWeightedWindow

