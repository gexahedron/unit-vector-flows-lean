module

public import JainFirst.Unconditional.Final.DirectConsumed

/-!
# Axiom audit for the direct endpoint with consumed compactifications

`jainFirstConjecture_of_directConsumedWitnesses` is a conditional theorem: its premise
`DirectConsumedWitnessConstruction` is open work.
-/

/-- info: 'JainFirst.Unconditional.consumedGraphCompactifications_of_graph' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.consumedGraphCompactifications_of_graph

/-- info: 'JainFirst.Unconditional.directConsumedWitnessConstruction_of_directWitnessConstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.directConsumedWitnessConstruction_of_directWitnessConstruction

/-- info: 'JainFirst.Unconditional.sourceOnlyWitnessConstruction_of_directConsumedWitnessConstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.sourceOnlyWitnessConstruction_of_directConsumedWitnessConstruction

/-- info: 'JainFirst.Unconditional.jainFirstConjecture_of_directConsumedWitnesses' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.jainFirstConjecture_of_directConsumedWitnesses

/-- The consumed endpoint ends in the unchanged target. -/
example : JainFirst.Unconditional.DirectConsumedWitnessConstruction →
    JainFirst.JainFirstConjecture :=
  JainFirst.Unconditional.jainFirstConjecture_of_directConsumedWitnesses
