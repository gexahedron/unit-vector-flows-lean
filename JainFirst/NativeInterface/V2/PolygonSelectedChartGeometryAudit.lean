module

public import JainFirst.Floer.V4.PairExistence.RoundGraphPolygonPairSelection
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonSymplecticFrame
public import JainFirst.Floer.V4.PolygonCharts.GraphPolygonTransportedNative
public import JainFirst.NativeInterface.V2.GraphPolygonAffineTubeRegion
public import JainFirst.NativeInterface.PolygonWeightedCenterZero

/-! Guards for the one selected pair family, native target frame and native polygon representation. -/

/-- info: 'JainFirst.Floer.V4.exists_roundGraphRelative_geometricGradedPolygonPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_roundGraphRelative_geometricGradedPolygonPairs

/-- info: 'JainFirst.Floer.V4.GraphPolygonReferenceField.rotationTangent_eval₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.GraphPolygonReferenceField.rotationTangent_eval₂

/-- info: 'JainFirst.Floer.V4.GraphPolygonReferenceField.verticalZero_eq_rotationTangent' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.GraphPolygonReferenceField.verticalZero_eq_rotationTangent

/-- info: 'JainFirst.Floer.V4.GraphPolygonReferenceField.verticalZero_eval₂' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.GraphPolygonReferenceField.verticalZero_eval₂

/-- info: 'JainFirst.Floer.V4.GraphPolygonReferenceField.planes_isLagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.GraphPolygonReferenceField.planes_isLagrangian

/-- info: 'JainFirst.Floer.V4.exists_graphPolygonTransported_native_of_reference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.V4.exists_graphPolygonTransported_native_of_reference

/-- info: 'JainFirst.NativeInterface.V2.norm_read_lt_of_mem_graphPolygonSpatialRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.norm_read_lt_of_mem_graphPolygonSpatialRegion

/-- info: 'JainFirst.NativeInterface.V2.graphPolygonSpatialRegion_subset_tubeRegion' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.graphPolygonSpatialRegion_subset_tubeRegion

/-- info: 'JainFirst.NativeInterface.V2.graphPolygonResidualInput_valueAt_mem' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.graphPolygonResidualInput_valueAt_mem

/-- info: 'JainFirst.NativeInterface.polygonLp_eq_zero_of_weightedResidualAlong_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygonLp_eq_zero_of_weightedResidualAlong_ae

