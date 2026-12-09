module

public import JainFirst.Unconditional.CrossBlock.Exclusion

/-!
# Axiom audit of the assembly of node `cross-block-bubbles`

Every theorem of `MatchedChain.lean`, `CrossIncoming.lean`, `Interface.lean`, `TotalIndex.lean` and `Exclusion.lean`
depends only on the three standard axioms. The theorems of `TotalIndex.lean` and `Exclusion.lean` are implications
from the propositions `RelativeChainEnergyIndex`, `ProfileBubbleMass` and `AllStripsRegular`, which are hypotheses.
-/

/--
info: 'JainFirst.Unconditional.CrossBlock.MatchedChain.single_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.MatchedChain.single_energy

/--
info: 'JainFirst.Unconditional.CrossBlock.MatchedChain.input_eq_output_of_stationary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.MatchedChain.input_eq_output_of_stationary

/--
info: 'JainFirst.Unconditional.CrossBlock.MatchedChain.exists_nonstationary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.MatchedChain.exists_nonstationary

/--
info: 'JainFirst.Unconditional.CrossBlock.incoming_crossing_points_ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.incoming_crossing_points_ne

/--
info: 'JainFirst.Unconditional.CrossBlock.CrossIncomingEnds.ne' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.CrossIncomingEnds.ne

/--
info: 'JainFirst.Unconditional.CrossBlock.MatchedChain.exists_nonstationary_of_crossIncoming' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.MatchedChain.exists_nonstationary_of_crossIncoming

/--
info: 'JainFirst.Unconditional.CrossBlock.lower_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.lower_mem_range

/--
info: 'JainFirst.Unconditional.CrossBlock.upper_mem_range' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.upper_mem_range

/--
info: 'JainFirst.Unconditional.CrossBlock.levelIndex_nonneg_of_regular' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.levelIndex_nonneg_of_regular

/--
info: 'JainFirst.Unconditional.CrossBlock.levelIndex_pos_of_regular_nonstationary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.levelIndex_pos_of_regular_nonstationary

/--
info: 'JainFirst.Unconditional.CrossBlock.chainIndex_pos_of_levels' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.chainIndex_pos_of_levels

/--
info: 'JainFirst.Unconditional.CrossBlock.chainIndex_pos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.chainIndex_pos

/--
info: 'JainFirst.Unconditional.CrossBlock.chainIndex_single' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.chainIndex_single

/--
info: 'JainFirst.Unconditional.CrossBlock.energy_eq_of_levelIndex_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.energy_eq_of_levelIndex_eq

/--
info: 'JainFirst.Unconditional.CrossBlock.levelIndex_eq_of_energy_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.levelIndex_eq_of_energy_eq

/--
info: 'JainFirst.Unconditional.CrossBlock.levelIndex_longitudinalShift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.levelIndex_longitudinalShift

/--
info: 'JainFirst.Unconditional.CrossBlock.chainIndex_nonpos_of_budget' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.chainIndex_nonpos_of_budget

/--
info: 'JainFirst.Unconditional.CrossBlock.exists_chain_index_nonpos_of_concentration' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.exists_chain_index_nonpos_of_concentration

/--
info: 'JainFirst.Unconditional.CrossBlock.not_concentrates' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.not_concentrates

/--
info: 'JainFirst.Unconditional.CrossBlock.not_concentrates_of_crossIncoming' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.not_concentrates_of_crossIncoming
