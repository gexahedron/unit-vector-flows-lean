module

public import JainFirst.NativeInterface.PolygonValueTubeTrueFrame
public import JainFirst.NativeInterface.PolygonValueTubeWeightedFrame
public import JainFirst.NativeInterface.PolygonAffineJointSurjection
public import JainFirst.NativeInterface.V2.GraphPolygonCenteredResidual
public import JainFirst.NativeInterface.V2.GraphPolygonCenteredSectionValues
public import JainFirst.NativeInterface.V2.GraphPolygonAffineCenteredTests
public import JainFirst.Floer.V4.PolygonCharts.GraphBraneAdaptedChart
public import JainFirst.NativeInterface.V2.HarmonicBlockSeedRetraction

/-! Axiom guards for the original polygon center equation and derivative. -/

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.exists_trueFrame_of_tube_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.exists_trueFrame_of_tube_eq

/-- info: 'JainFirst.NativeInterface.PolygonValueTube.weightedFrame_apply' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonValueTube.weightedFrame_apply

/-- info: 'JainFirst.NativeInterface.polygonAffineParameterSection_add_right' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygonAffineParameterSection_add_right

/-- info: 'JainFirst.NativeInterface.surjective_fderiv_polygonAffineParameterSection_joint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.surjective_fderiv_polygonAffineParameterSection_joint

/-- info: 'JainFirst.NativeInterface.V2.polygonW1p_zero_rawJet' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.polygonW1p_zero_rawJet

/-- info: 'JainFirst.NativeInterface.V2.graphPolygonTransportedTubeMap_center_zero_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.graphPolygonTransportedTubeMap_center_zero_eqOn

/-- info: 'JainFirst.NativeInterface.V2.graphPolygon_cylindricalResidual_center_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.graphPolygon_cylindricalResidual_center_zero

/-- info: 'JainFirst.NativeInterface.V2.graphPolygonCenteredSectionValues_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.graphPolygonCenteredSectionValues_ae

/-- info: 'JainFirst.NativeInterface.V2.exists_graphPolygonAffine_center_tests' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_graphPolygonAffine_center_tests

/-- info: 'JainFirst.Floer.V4.exists_graphBrane_adaptedChart_of_compatible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_graphBrane_adaptedChart_of_compatible

/-- info: 'JainFirst.NativeInterface.V2.harmonicBlockSeedRetractionSlot_clipped_eq_native' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.harmonicBlockSeedRetractionSlot_clipped_eq_native
