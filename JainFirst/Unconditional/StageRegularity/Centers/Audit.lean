module

public import JainFirst.Unconditional.StageRegularity.Centers.JointCenters
public import JainFirst.Unconditional.StageRegularity.Assembly

/-!
# Audit of package C of `mixed-regularity`

Enforced three-axiom guards, one per public theorem of `Centers/JointCenters.lean`, an example
showing that the package statement `JointCentersExist` is proved with no further hypothesis, and an
example showing that, with packages C and T proved, the checked assembly
`mixedRegularity_of_packages` needs only `ResidualRegular`.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageRegularity

/-- info: 'JainFirst.Unconditional.StageRegularity.exists_mixedStageCompatibleCore_certifiedJetBackground' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.exists_mixedStageCompatibleCore_certifiedJetBackground

/-- info: 'JainFirst.Unconditional.StageRegularity.isFredholm_spatialLinearization_of_fredholmAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.isFredholm_spatialLinearization_of_fredholmAt

/-- info: 'JainFirst.Unconditional.StageRegularity.jointCentersExist_of' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.jointCentersExist_of

/-- info: 'JainFirst.Unconditional.StageRegularity.jointCentersExist' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.jointCentersExist

/-- Package C: the statement `JointCentersExist` holds with no hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : JointCentersExist G φ :=
  jointCentersExist G φ

/-- Package C in the implication form of the plan. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    JointSectionExists G φ → UniversalAtVisit G φ → FrameConjugacy G φ → JointCentersExist G φ :=
  jointCentersExist_of G φ

/-- With packages C and T proved, the checked assembly needs only the residual selection. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (hR : ResidualRegular G φ) : MixedRegularity G φ :=
  mixedRegularity_of_packages G φ (jointCentersExist G φ) hR (frameConjugacy G φ)

end JainFirst.Unconditional.StageRegularity
