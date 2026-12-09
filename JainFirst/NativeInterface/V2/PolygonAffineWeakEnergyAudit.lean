module

public import JainFirst.NativeInterface.PolygonWeakInteriorRestriction
public import JainFirst.NativeInterface.PolygonClassicalJet
public import JainFirst.NativeInterface.PolygonAffineWeakEquation
public import JainFirst.NativeInterface.V2.GraphPolygonClosedAffineWeakEquation
public import JainFirst.NativeInterface.V2.HarmonicPolygonChartFrame
public import JainFirst.NativeInterface.V2.GraphPolygonBoundaryRegularity
public import JainFirst.NativeInterface.V2.GraphPolygonCenteredNativeFrame
public import JainFirst.Floer.V5.Native.GraphPolygonSelectedUniversal
public import JainFirst.NativeInterface.V2.HarmonicBlockSeedOperatorDomain
public import JainFirst.NativeInterface.PolygonEndSquareIntegrable
public import JainFirst.Analysis.CompactFiberDirectionalDifference
public import JainFirst.Floer.V4.PolygonCharts.ChordFlowRawLongitudinal

/-! Axiom guards for the actual affine polygon weak equation, side regularity,
selected parameter detection and longitudinal energy estimates. -/

/-- info: 'JainFirst.NativeInterface.isWeakCauchyRiemannOn_polygon_openDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.isWeakCauchyRiemannOn_polygon_openDisc

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.valueAt_rawJet_of_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.valueAt_rawJet_of_contDiffOn

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.mem_core_of_valueAt_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.mem_core_of_valueAt_contDiffOn

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.polygonAffineParameterSection_zero_weakEquation_openDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.polygonAffineParameterSection_zero_weakEquation_openDisc

/-- info: 'JainFirst.NativeInterface.V2.graphPolygon_affineSection_zero_physicalWeak' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.graphPolygon_affineSection_zero_physicalWeak

/-- info: 'JainFirst.NativeInterface.V2.harmonicPolygonChartStructure_intertwines' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.harmonicPolygonChartStructure_intertwines

/-- info: 'JainFirst.NativeInterface.V2.harmonicPolygonChartStructure_square' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.harmonicPolygonChartStructure_square

/-- info: 'JainFirst.NativeInterface.V2.graphPolygon_weakValue_smoothAt_side' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.graphPolygon_weakValue_smoothAt_side

/-- info: 'JainFirst.NativeInterface.V2.exists_graphPolygon_center_nativeWeightedFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_graphPolygon_center_nativeWeightedFrame

/-- info: 'JainFirst.Floer.V5.Native.surjective_graphPolygonSelectedUniversal' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V5.Native.surjective_graphPolygonSelectedUniversal

/-- info: 'JainFirst.NativeInterface.V2.exists_harmonicBlockSeedOperatorDomain' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_harmonicBlockSeedOperatorDomain

/-- info: 'JainFirst.NativeInterface.PolygonEndLocalization.memLp_two_polygonEnd_of_weightedJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonEndLocalization.memLp_two_polygonEnd_of_weightedJet

/-- info: 'JainFirst.Analysis.exists_fiberDifference_comp_direction_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.exists_fiberDifference_comp_direction_bound

/-- info: 'JainFirst.Floer.V4.exists_chordFlowRawEnd_longitudinal_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_chordFlowRawEnd_longitudinal_bound
