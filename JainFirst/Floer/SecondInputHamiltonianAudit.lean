module

import JainFirst.Floer.TwoInputFirstSewing
import JainFirst.Floer.SecondInputHamiltonianLimits
import JainFirst.Floer.SecondInputSewingAdapter

/-! Axiom checks for the common-source second-input perturbations and shared triangles. -/

/--
info: 'JainFirst.NativeInterface.V2.twoInputTrianglePolygonData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.twoInputTrianglePolygonData

/--
info: 'JainFirst.NativeInterface.V2.twoInputTrianglePolygonData_matchesEnds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.twoInputTrianglePolygonData_matchesEnds

/--
info: 'JainFirst.NativeInterface.V2.twoInputFirstParentPolygonData_patch_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.twoInputFirstParentPolygonData_patch_form

/--
info: 'JainFirst.NativeInterface.V2.twoInputFirstParentPolygonData_matchesEnds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.twoInputFirstParentPolygonData_matchesEnds

/--
info: 'JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputComponentRegions_cover' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputComponentRegions_cover

/--
info: 'JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputSewnPolygonData_patch_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputSewnPolygonData_patch_form

/--
info: 'JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputParentPolygonData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputParentPolygonData

/--
info: 'JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputParentPolygonData_matchesEnds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputParentPolygonData_matchesEnds

/--
info: 'JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputParentPolygonData_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputParentPolygonData_tangent

/--
info: 'JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputParentPolygonData_patch_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputParentPolygonData_patch_form

/--
info: 'JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputParentPolygonData_compact_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputParentPolygonData_compact_form

/--
info: 'JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputSewingRadius_dilation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputSewingRadius_dilation

/--
info: 'JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputSewingCompatible_of_commonSource_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.CommonOutputSewing.secondInputSewingCompatible_of_commonSource_data

/--
info: 'JainFirst.NativeInterface.V2.CommonOutputSewing.twoInputFirstSewingCompatible_of_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.CommonOutputSewing.twoInputFirstSewingCompatible_of_data
