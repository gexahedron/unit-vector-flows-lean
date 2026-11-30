module

import JainFirst.Floer.OneNodeHamiltonianSewing

/-! Axiom checks for the actual one-node parent and its two fixed components. -/

/--
info: 'JainFirst.NativeInterface.V2.oneNodeTrianglePolygonData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNodeTrianglePolygonData

/--
info: 'JainFirst.NativeInterface.V2.oneNodeParentPolygonData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNodeParentPolygonData

/--
info: 'JainFirst.NativeInterface.V2.oneNodeTrianglePolygonData_matchesEnds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNodeTrianglePolygonData_matchesEnds

/--
info: 'JainFirst.NativeInterface.V2.oneNodeParentPolygonData_matchesEnds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNodeParentPolygonData_matchesEnds

/--
info: 'JainFirst.NativeInterface.V2.oneNodeParentPolygonData_tangent' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNodeParentPolygonData_tangent

/--
info: 'JainFirst.NativeInterface.V2.oneNodeParentPolygonData_patch_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNodeParentPolygonData_patch_form

/--
info: 'JainFirst.NativeInterface.V2.oneNodeParentPolygonData_compact_form' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNodeParentPolygonData_compact_form

/--
info: 'JainFirst.NativeInterface.V2.oneNodeSewingCompatible_of_data' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.oneNodeSewingCompatible_of_data
