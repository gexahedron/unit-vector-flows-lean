module

public import JainFirst.Unconditional.DiscRightInverse.Coherence

/-!
# Audit of `Coherence.lean` (lane `disc_right_inverse`, part 2)

Enforced axiom guards (`#guard_msgs`) for EVERY public declaration of
`JainFirst.Unconditional.DiscRightInverse.Coherence`: only `propext`, `Classical.choice`,
`Quot.sound`.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.DiscRightInverse

set_option autoImplicit false

/-- info: 'JainFirst.Unconditional.DiscRightInverse.stripValueReader_unique' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.stripValueReader_unique

/-- info: 'JainFirst.Unconditional.DiscRightInverse.trineStationaryChart_indep' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.trineStationaryChart_indep

/-- info: 'JainFirst.Unconditional.DiscRightInverse.TrineFaceChart.exists_reparametrization_fibreRepresentative' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.TrineFaceChart.exists_reparametrization_fibreRepresentative

/-- info: 'JainFirst.Unconditional.DiscRightInverse.lowerNodeEvaluation_eq_lowerChartNodeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.lowerNodeEvaluation_eq_lowerChartNodeEvaluation

/-- info: 'JainFirst.Unconditional.DiscRightInverse.upperNodeEvaluation_eq_upperChartNodeEvaluation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscRightInverse.upperNodeEvaluation_eq_upperChartNodeEvaluation

end JainFirst.Unconditional.DiscRightInverse
