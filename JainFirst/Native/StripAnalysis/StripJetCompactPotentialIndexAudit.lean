module

public import JainFirst.Native.StripAnalysis.StripJetCompactPotentialIndex

/-! Axiom checks for the exact value-slot correction and its Fredholm-index comparison. -/

/-- info: 'JainFirst.Native.StripAnalysis.stripJetOperator_eq_add_weightedValue' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.stripJetOperator_eq_add_weightedValue

/-- info: 'JainFirst.Native.StripAnalysis.fredholm_index_stripJetOperator_of_compact_potential_difference' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.fredholm_index_stripJetOperator_of_compact_potential_difference
