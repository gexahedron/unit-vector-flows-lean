module

public import JainFirst.Unconditional.Final.DirectConsumedLifts

/-!
# Axiom audit for the consumed endpoint restricted to factorizing vertex lifts

`jainFirstConjecture_of_directConsumedLiftsWitnesses` is a conditional theorem: its premise
`DirectConsumedLiftsWitnessConstruction` is open work.
-/

/-- info: 'JainFirst.Unconditional.directConsumedLiftsWitnessConstruction_of_directConsumed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.directConsumedLiftsWitnessConstruction_of_directConsumed

/-- info: 'JainFirst.Unconditional.jainFirstConjecture_of_directConsumedLiftsWitnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.jainFirstConjecture_of_directConsumedLiftsWitnesses

/-- The restricted endpoint ends in the unchanged target. -/
example : JainFirst.Unconditional.DirectConsumedLiftsWitnessConstruction →
    JainFirst.JainFirstConjecture :=
  JainFirst.Unconditional.jainFirstConjecture_of_directConsumedLiftsWitnesses
