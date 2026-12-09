module

public import JainFirst.Pairwise.MixedStageCobordismRelativePhaseWeightedShiftOrbit

/-! Audit the genuine original weighted shift and its identified phase pairing. -/

namespace JainFirst.Pairwise

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativePhaseWeightedShiftFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_mixedStageCobordismRelativePhaseWeightedShiftFamily

/-- info: 'JainFirst.Pairwise.mixedStageCobordismRelativePhaseWeightedShift_hasDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms mixedStageCobordismRelativePhaseWeightedShift_hasDerivAt

/-- info: 'JainFirst.Pairwise.exists_mixedStageCobordismRelativePhaseWeightedShiftOrbit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_mixedStageCobordismRelativePhaseWeightedShiftOrbit

end JainFirst.Pairwise
