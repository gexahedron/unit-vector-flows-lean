module

public import JainFirst.Native.StripAnalysis.DecayingMembership

/-! Public-import guards for actual weighted-jet approximation and decay membership. -/

/--
info: 'JainFirst.Native.StripAnalysis.exists_stripCore_approximation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_stripCore_approximation

/--
info: 'JainFirst.Native.StripAnalysis.mem_stripW1p_of_smooth' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.mem_stripW1p_of_smooth

/--
info: 'JainFirst.Analysis.memLp_exp_neg_mul_abs_strip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.memLp_exp_neg_mul_abs_strip

/--
info: 'JainFirst.Analysis.memLp_strip_of_exp_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.memLp_strip_of_exp_bound

/--
info: 'JainFirst.Analysis.exists_global_strip_exp_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.exists_global_strip_exp_bound

/--
info: 'JainFirst.Analysis.memLp_strip_of_exp_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Analysis.memLp_strip_of_exp_decay

/--
info: 'JainFirst.Native.StripAnalysis.memLp_stripJet_of_exp_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.memLp_stripJet_of_exp_decay

/--
info: 'JainFirst.Native.StripAnalysis.exists_stripW1p_of_exp_decay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Native.StripAnalysis.exists_stripW1p_of_exp_decay

