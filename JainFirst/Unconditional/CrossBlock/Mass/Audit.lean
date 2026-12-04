module

public import JainFirst.Unconditional.CrossBlock.Mass.Literal

/-!
# Axiom audit of the mass-budget results

Action `cross-block-bubbles--profile-bubble-mass`: energy constancy, the one-sided budget of a retained chain, the
bubble costs (discs on the lower and upper labels, spheres) and the reduction of `ProfileBubbleMass` to the two
compactness statements `CylindricalLocalBubble` and `CylindricalChainExtraction` depend only on the three standard
axioms. Those two statements, the energy-index identity, the window and the factor monotonicity are hypotheses of
`profileBubbleMass_literal`; they are not proved.
-/

/--
info: 'JainFirst.Unconditional.CrossBlock.energy_eq_first_of_levelIndex_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.energy_eq_first_of_levelIndex_two

/--
info: 'JainFirst.Unconditional.CrossBlock.energy_le_first_of_levelIndex_two' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.energy_le_first_of_levelIndex_two

/--
info: 'JainFirst.Unconditional.CrossBlock.RetainedProfileChain.energy_add_cost_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.RetainedProfileChain.energy_add_cost_le

/--
info: 'JainFirst.Unconditional.CrossBlock.RetainedProfileChain.energy_add_area_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.RetainedProfileChain.energy_add_area_le

/--
info: 'JainFirst.Unconditional.CrossBlock.localCost_two_pi_of_concentration' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.localCost_two_pi_of_concentration

/--
info: 'JainFirst.Unconditional.CrossBlock.exists_retained_chain_two_pi_of_concentrates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.exists_retained_chain_two_pi_of_concentrates

/--
info: 'JainFirst.Unconditional.CrossBlock.profileBubbleMass_of_compactness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.profileBubbleMass_of_compactness

/--
info: 'JainFirst.Unconditional.CrossBlock.holomorphicDisc_area_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.holomorphicDisc_area_pos

/--
info: 'JainFirst.Unconditional.CrossBlock.holomorphicSphere_area_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.holomorphicSphere_area_pos

/--
info: 'JainFirst.Unconditional.CrossBlock.upperLabel_two_pi_le_disc_area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.upperLabel_two_pi_le_disc_area

/--
info: 'JainFirst.Unconditional.CrossBlock.lowerLabel_two_pi_le_disc_area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.lowerLabel_two_pi_le_disc_area

/--
info: 'JainFirst.Unconditional.CrossBlock.sphere_area_mem_four_pi' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.sphere_area_mem_four_pi

/--
info: 'JainFirst.Unconditional.CrossBlock.four_pi_le_sphere_area' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.four_pi_le_sphere_area

/--
info: 'JainFirst.Unconditional.CrossBlock.frozenBubbleCost_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.frozenBubbleCost_literal

/--
info: 'JainFirst.Unconditional.CrossBlock.exists_retained_chain_two_pi_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.exists_retained_chain_two_pi_literal

/--
info: 'JainFirst.Unconditional.CrossBlock.profileBubbleMass_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.profileBubbleMass_literal
