module

public import JainFirst.Unconditional.CrossBlock.NodeSummary

/-!
# Axiom audit of the node summary of `cross-block-bubbles`

Both theorems of `NodeSummary.lean` depend only on the three standard axioms.
-/

/--
info: 'JainFirst.Unconditional.CrossBlock.crossBlock_exclusion_literal' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.crossBlock_exclusion_literal

/--
info: 'JainFirst.Unconditional.CrossBlock.crossBlock_exclusion_literal_of_crossIncoming' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.CrossBlock.crossBlock_exclusion_literal_of_crossIncoming
