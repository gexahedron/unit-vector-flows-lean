module

public import JainFirst.Native.StripAnalysis.Translation

/-! Public-import checks for actual Hamiltonian-strip translation jets. -/

/--
info: 'JainFirst.Native.StripAnalysis.strip_translation_jet_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.strip_translation_jet_ne_zero

/--
info: 'JainFirst.Native.StripAnalysis.exists_strip_translation_slice_of_exp_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_strip_translation_slice_of_exp_decay

