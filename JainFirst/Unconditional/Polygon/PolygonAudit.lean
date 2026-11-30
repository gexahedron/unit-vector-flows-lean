module

public import JainFirst.Unconditional.Polygon.CutObstruction
public import JainFirst.Unconditional.Polygon.AnalyticPullback
public import JainFirst.Unconditional.Polygon.Observe

/-!
# Axiom audit for the Gate 2 polygon packages

`not_realizes_fredholm_of_cut` is the chart-level obstruction at output-angle-zero
representatives, with the rotation family of solutions as an explicit hypothesis.
The pullback transfers are unconditional.
-/

/--
info: 'JainFirst.Unconditional.Polygon.false_of_fredholm_invisible_zeros' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.false_of_fredholm_invisible_zeros

/--
info: 'JainFirst.Unconditional.Polygon.hasFDerivAt_outputPuncture_of_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.hasFDerivAt_outputPuncture_of_cut

/--
info: 'JainFirst.Unconditional.Polygon.not_realizes_fredholm_of_cut' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.not_realizes_fredholm_of_cut

/--
info: 'JainFirst.Unconditional.Polygon.analyticRealization_pullback' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.analyticRealization_pullback

/--
info: 'JainFirst.Unconditional.Polygon.regularity_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.regularity_pullback

/--
info: 'JainFirst.Unconditional.Polygon.indexGrading_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.indexGrading_pullback

/--
info: 'JainFirst.Unconditional.Polygon.analyticFields_pullback' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.analyticFields_pullback

/--
info: 'JainFirst.Unconditional.Polygon.exists_separating_seq_dual' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.exists_separating_seq_dual

/--
info: 'JainFirst.Unconditional.Polygon.exists_injective_observe' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.exists_injective_observe

/--
info: 'JainFirst.Unconditional.Polygon.continuous_eq_zero_of_im_ne_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Polygon.continuous_eq_zero_of_im_ne_zero
