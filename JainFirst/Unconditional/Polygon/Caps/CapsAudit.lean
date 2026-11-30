module

public import JainFirst.Unconditional.Polygon.Caps.ExcisionAlgebra
public import JainFirst.Unconditional.Polygon.Caps.CapDomain
public import JainFirst.Unconditional.Polygon.Caps.CapSobolev
public import JainFirst.Unconditional.Polygon.Caps.InputCapData

/-!
# Axiom audit for the gate2-caps package (Seidel §11–12 caps, gluing (11.9) by excision)
-/

/--
info: 'JainFirst.Unconditional.Polygon.Caps.index_add_of_excision' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.index_add_of_excision

/--
info: 'JainFirst.Unconditional.Polygon.Caps.ExcisionMaps.commutator_isCompact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.ExcisionMaps.commutator_isCompact

/--
info: 'JainFirst.Unconditional.Polygon.Caps.ExcisionMaps.equiv' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.ExcisionMaps.equiv

/--
info: 'JainFirst.Unconditional.Polygon.Caps.reflectEnd' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.reflectEnd

/--
info: 'JainFirst.Unconditional.Polygon.Caps.AffineEndRadiiCaps.inputCapEnd_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.AffineEndRadiiCaps.inputCapEnd_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.AffineEndRadiiCaps.outputCapEnd_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.AffineEndRadiiCaps.outputCapEnd_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.capSobolevData_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.capSobolevData_valid

/--
info: 'JainFirst.Unconditional.Polygon.Caps.capSobolevData_on_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.capSobolevData_on_strip

/--
info: 'JainFirst.Unconditional.Polygon.Caps.inputCapSobolevData_valid' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.inputCapSobolevData_valid

/--
info: 'JainFirst.Unconditional.Polygon.Caps.strip_fderiv_apply' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.strip_fderiv_apply

/--
info: 'JainFirst.Unconditional.Polygon.Caps.inputCapSobolevData_cylindrical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.inputCapSobolevData_cylindrical

/--
info: 'JainFirst.Unconditional.Polygon.Caps.inputCapSobolevData_eq_polygon' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.Polygon.Caps.inputCapSobolevData_eq_polygon
