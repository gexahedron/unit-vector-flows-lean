module

public import JainFirst.Unconditional.Polygon.Torus.FrameReduction

/-!
# Axiom audit for the torus strip regularity analytic core (gate2-torus)

Theorem A (`surjective_of_frames`) and the two scalar annihilator lemmas.
-/

/--
info: 'JainFirst.Unconditional.Polygon.Torus.eq_zero_of_stripCore' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Torus.eq_zero_of_stripCore

/--
info: 'JainFirst.Unconditional.Polygon.Torus.scalarStripModeRate_add_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Torus.scalarStripModeRate_add_ne_zero

/--
info: 'JainFirst.Unconditional.Polygon.Torus.eq_zero_of_annihilates_scalarStripOperator_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Torus.eq_zero_of_annihilates_scalarStripOperator_const

/--
info: 'JainFirst.Unconditional.Polygon.Torus.eq_zero_of_annihilates_scalarStripAngled_const' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Torus.eq_zero_of_annihilates_scalarStripAngled_const

/--
info: 'JainFirst.Unconditional.Polygon.Torus.stripDbar_expMul' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Torus.stripDbar_expMul

/--
info: 'JainFirst.Unconditional.Polygon.Torus.ae_eq_zero_on_decayingFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Torus.ae_eq_zero_on_decayingFrame

/--
info: 'JainFirst.Unconditional.Polygon.Torus.ae_eq_zero_on_angledFrame' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Torus.ae_eq_zero_on_angledFrame

/--
info: 'JainFirst.Unconditional.Polygon.Torus.surjective_of_frames' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Torus.surjective_of_frames
