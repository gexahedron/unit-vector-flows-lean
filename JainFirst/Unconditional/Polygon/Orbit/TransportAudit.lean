module

public import JainFirst.Unconditional.Polygon.Orbit.SelectedCountPremises

/-!
# Axiom audit for package 1 of gate2-cover (`hE`)

Uniform convergence of the normalized source transitions (`TransportUniformAt`,
`TransportArgUniformAt`) at every admissible parameter, the resulting expanded-disc comparison
`selected_hE`, and endpoint row M2 with `hE` discharged.
-/

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.transportUniformAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.transportUniformAt

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.transportArgUniformAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.transportArgUniformAt

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.selected_hE' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.selected_hE

/--
info: 'JainFirst.Unconditional.Polygon.Orbit.selected_directCountPremises_of_torus_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Orbit.selected_directCountPremises_of_torus_zero
