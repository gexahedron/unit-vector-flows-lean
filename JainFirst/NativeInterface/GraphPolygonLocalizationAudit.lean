module

public import JainFirst.NativeInterface.PolygonEndCompactValue
public import JainFirst.NativeInterface.V2.GraphPolygonCompatibleField
public import JainFirst.NativeInterface.GraphPolygonBodyEndPartition
public import JainFirst.NativeInterface.PolygonLocalFredholm

/-! Standard-axiom checks for actual polygon localization and assembly. -/

/-- info: 'JainFirst.NativeInterface.PolygonEndLocalization.endWeightedValueRead_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonEndLocalization.endWeightedValueRead_ae

/-- info: 'JainFirst.NativeInterface.PolygonEndLocalization.isCompactOperator_endWeightedValueRead_mul' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonEndLocalization.isCompactOperator_endWeightedValueRead_mul

/-- info: 'JainFirst.NativeInterface.V2.exists_graphPolygonCompatibleField' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.exists_graphPolygonCompatibleField

/-- info: 'JainFirst.NativeInterface.PolygonBodyLocalization.BoundaryPatch.exists_graph_coreFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonBodyLocalization.BoundaryPatch.exists_graph_coreFrame

/-- info: 'JainFirst.NativeInterface.PolygonBodyLocalization.InteriorPatch.exists_compatible_coreFrame' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonBodyLocalization.InteriorPatch.exists_compatible_coreFrame

/-- info: 'JainFirst.NativeInterface.PolygonBodyLocalization.BoundaryPatch.exists_physical_frameWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonBodyLocalization.BoundaryPatch.exists_physical_frameWindow

/-- info: 'JainFirst.NativeInterface.PolygonBodyLocalization.InteriorPatch.exists_physical_frameWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonBodyLocalization.InteriorPatch.exists_physical_frameWindow

/-- info: 'JainFirst.NativeInterface.PolygonBodyLocalization.exists_graph_modelLagrangian' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonBodyLocalization.exists_graph_modelLagrangian

/-- info: 'JainFirst.NativeInterface.PolygonBodyLocalization.exists_graphBodyFrameWindow' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonBodyLocalization.exists_graphBodyFrameWindow

/-- info: 'JainFirst.NativeInterface.PolygonBodyLocalization.exists_finite_graphBodyFrameCover' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonBodyLocalization.exists_finite_graphBodyFrameCover

/-- info: 'JainFirst.NativeInterface.PolygonBodyLocalization.bodyEnd_partition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonBodyLocalization.bodyEnd_partition

/-- info: 'JainFirst.NativeInterface.PolygonBodyLocalization.exists_finite_graphBodyEndPartition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.PolygonBodyLocalization.exists_finite_graphBodyEndPartition

/-- info: 'JainFirst.NativeInterface.polygon_isFredholm_of_localModels' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.polygon_isFredholm_of_localModels


