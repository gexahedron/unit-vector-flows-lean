module

public import JainFirst.Unconditional.Polygon.Torus.RegularityReduction
public import JainFirst.Unconditional.Polygon.Torus.FrameControl

/-!
# Axiom audit for the torus regularity reduction and the Theorem A control (gate2-torus)
-/

/--
info: 'JainFirst.Unconditional.Polygon.Torus.heightStripRegularity_of_frameInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Torus.heightStripRegularity_of_frameInput

/--
info: 'JainFirst.Unconditional.Polygon.Torus.torusStripRegularity_of_frameInput' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Torus.torusStripRegularity_of_frameInput
/--
info: 'JainFirst.Unconditional.Polygon.Torus.exists_stripW1p_of_angledTest' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Torus.exists_stripW1p_of_angledTest

/--
info: 'JainFirst.Unconditional.Polygon.Torus.surjective_angledControl' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.Torus.surjective_angledControl
