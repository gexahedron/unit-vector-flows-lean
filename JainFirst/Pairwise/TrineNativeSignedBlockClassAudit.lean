module

public import JainFirst.Pairwise.TrineNativeSignedBlockClass

/-! Axiom checks for the native-to-block signed class transport. -/

/-- info: 'JainFirst.Pairwise.TrineReindex.trineNativeBlockClassMap_disc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineReindex.trineNativeBlockClassMap_disc

/-- info: 'JainFirst.Pairwise.TrineReindex.trineNativeBlockClassMap_strip_sub' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineReindex.trineNativeBlockClassMap_strip_sub

/-- info: 'JainFirst.Pairwise.TrineReindex.trineNativeBlockClassMap_strip_sub_closed' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.TrineReindex.trineNativeBlockClassMap_strip_sub_closed
