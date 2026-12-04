module

public import JainFirst.Unconditional.StageRegularity.Assembly

/-!
# Audit of the survey modules of `mixed-regularity`

Enforced three-axiom guards for the assembly theorems, and examples recording the exact shape of
the checked implication (package statements as hypotheses, nothing else).
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageRegularity

/-- info: 'JainFirst.Unconditional.StageRegularity.surjective_of_mixedStripRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.surjective_of_mixedStripRegular

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedRegularity_of_packages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedRegularity_of_packages

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedRegularityOrder_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedRegularityOrder_of

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedRegularityOrder_of_packages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedRegularityOrder_of_packages

/-- The checked plan: exactly the three package statements imply the action. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    JointCentersExist G φ → ResidualRegular G φ → FrameConjugacy G φ → MixedRegularity G φ :=
  mixedRegularity_of_packages G φ

/-- The order form follows from the action and the proved order of `selected-weight`. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : MixedRegularity G φ → MixedRegularityOrder G φ :=
  mixedRegularityOrder_of G φ

end JainFirst.Unconditional.StageRegularity
