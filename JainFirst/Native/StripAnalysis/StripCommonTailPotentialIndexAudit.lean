module

public import JainFirst.Native.StripAnalysis.StripCommonTailPotentialIndex

/-! Standard-axiom audit of compactness and exact index transport for common
nonzero asymptotic potentials. -/

/-- info: 'JainFirst.Native.StripAnalysis.isCompactOperator_stripPotential_sub_of_common_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.isCompactOperator_stripPotential_sub_of_common_tails

/-- info: 'JainFirst.Native.StripAnalysis.fredholm_index_stripJetOperator_of_common_tail_potentials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.fredholm_index_stripJetOperator_of_common_tail_potentials

/-- info: 'JainFirst.Native.StripAnalysis.fredholm_index_stripJetOperator_of_common_principal_and_tails' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.fredholm_index_stripJetOperator_of_common_principal_and_tails
