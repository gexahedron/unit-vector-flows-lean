module

public import JainFirst.Unconditional.StageRegularity.Universal.AtVisit
public import JainFirst.Unconditional.StageRegularity.Universal.JointOnto

/-!
# Audit of package U of `mixed-regularity`

Enforced three-axiom guards, one per public theorem of `Universal/AmbientAction.lean`,
`Universal/AtVisit.lean` and `Universal/JointOnto.lean`, and an example showing that the package
statement `UniversalAtVisit` is proved with no further hypothesis.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageRegularity

/-- info: 'JainFirst.Unconditional.StageRegularity.surjective_mixedStageAmbientParameterAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.surjective_mixedStageAmbientParameterAction

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedStageRelativeParameterValue_eq_ambientAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedStageRelativeParameterValue_eq_ambientAction

/-- info: 'JainFirst.Unconditional.StageRegularity.exists_mixedStageCutoffAmbientParameterAction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.exists_mixedStageCutoffAmbientParameterAction

/-- info: 'JainFirst.Unconditional.StageRegularity.surjective_mixedStageJoint_partials' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.surjective_mixedStageJoint_partials

/-- info: 'JainFirst.Unconditional.StageRegularity.universalAtVisit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.universalAtVisit

/-- info: 'JainFirst.Unconditional.StageRegularity.jointSection_fredholm_onto_of_universalAtVisit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.jointSection_fredholm_onto_of_universalAtVisit

/-- Package U: the statement `UniversalAtVisit` holds with no hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : UniversalAtVisit G φ :=
  universalAtVisit G φ

end JainFirst.Unconditional.StageRegularity
