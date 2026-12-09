module

import JainFirst.Floer.FiniteWeightedJetLimits

/-! Axiom checks for parameter-dependent finite mixtures of spatial jets. -/

/-- info: 'JainFirst.Floer.tendstoUniformlyOn_weightedFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.tendstoUniformlyOn_weightedFinset

/-- info: 'JainFirst.Floer.tendstoUniformlyOn_iteratedFDerivWithin_weightedFinset' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Floer.tendstoUniformlyOn_iteratedFDerivWithin_weightedFinset
