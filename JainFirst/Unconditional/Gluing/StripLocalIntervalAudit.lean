module

public import JainFirst.Unconditional.Gluing.StripLocalInterval

/-!
# Axiom audit for Gate 4 package G4-LOC (strips)

Index-two points of the native strip quotient are locally intervals, from the accepted pair
regularity and the regular level-set chart.
-/

/--
info: 'JainFirst.Unconditional.Gluing.exists_nhds_homeomorph_real_of_slicedZero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Gluing.exists_nhds_homeomorph_real_of_slicedZero

/--
info: 'JainFirst.Unconditional.Gluing.exists_nhds_homeomorph_real_of_realizedChart' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Gluing.exists_nhds_homeomorph_real_of_realizedChart

/--
info: 'JainFirst.Unconditional.Gluing.exists_nhds_homeomorph_real_of_pairRegularity' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
-/
#guard_msgs in
#print axioms JainFirst.Unconditional.Gluing.exists_nhds_homeomorph_real_of_pairRegularity
