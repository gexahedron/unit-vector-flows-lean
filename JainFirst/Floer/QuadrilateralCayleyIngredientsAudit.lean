module

import JainFirst.Floer.CenteredCayleyTime
import JainFirst.Floer.QuadrilateralBaselineHamiltonians
import JainFirst.Floer.QuadrilateralBaselineSmooth
import JainFirst.Floer.TwoInputCayleyInheritance
import JainFirst.Floer.FirstInputOuterRestrictions
import JainFirst.Floer.QuadrilateralCommonRetreat
import JainFirst.Floer.PolygonDataInterpolation

/-! Axiom audit for the geometric and Hamiltonian ingredients of both collar transitions. -/

/--
info: 'JainFirst.Floer.CayleyEnds.centeredTime_differential_endChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.CayleyEnds.centeredTime_differential_endChart

/--
info: 'JainFirst.Floer.CayleyEnds.centeredTime_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.CayleyEnds.centeredTime_tangent

/--
info: 'JainFirst.NativeInterface.V2.quadrilateralBaselinePolygonData_matchesEnds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.quadrilateralBaselinePolygonData_matchesEnds

/--
info: 'JainFirst.NativeInterface.V2.quadrilateralBaselinePolygonData_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.quadrilateralBaselinePolygonData_tangent

/--
info: 'JainFirst.NativeInterface.V2.quadrilateralBaselinePolygonData_family_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.quadrilateralBaselinePolygonData_family_smooth

/--
info: 'JainFirst.NativeInterface.V2.quadrilateralBaselineEndChart_family_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.quadrilateralBaselineEndChart_family_smooth

/--
info: 'JainFirst.NativeInterface.V2.firstParentEndChart_centeredStrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.firstParentEndChart_centeredStrip

/--
info: 'JainFirst.NativeInterface.V2.CommonOutputSewing.secondParentEndChart_centeredStrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.CommonOutputSewing.secondParentEndChart_centeredStrip

/--
info: 'JainFirst.NativeInterface.V2.twoInputRawFirstParentPolygonData_matchesEnds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.twoInputRawFirstParentPolygonData_matchesEnds

/--
info: 'JainFirst.NativeInterface.V2.twoInputRawFirstParentPolygonData_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.twoInputRawFirstParentPolygonData_tangent

/--
info: 'JainFirst.NativeInterface.V2.quadrilateralBaseline_first_radius_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.quadrilateralBaseline_first_radius_le

/--
info: 'JainFirst.NativeInterface.V2.quadrilateralBaseline_second_radius_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.quadrilateralBaseline_second_radius_le

/--
info: 'JainFirst.Floer.interpolateShortenedPolygonData_matchesEnds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.interpolateShortenedPolygonData_matchesEnds
