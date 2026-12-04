module

public import JainFirst.Unconditional.StageRegularity.Main.AllStrips
public import JainFirst.Unconditional.StageRegularity.Main.ResidualMember

/-!
# Audit of the action `mixed-regularity`

Enforced three-axiom guards for the four closing theorems, and examples showing that the action
statements (`MixedRegularity`, `MixedRegularityOrder`, `MixedRegularityAll`,
`MixedRegularityAllOrder`) and the package statements hold with no hypothesis.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageRegularity

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedRegularity' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedRegularity

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedRegularityOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedRegularityOrder

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedRegularityAll' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedRegularityAll

/-- info: 'JainFirst.Unconditional.StageRegularity.mixedRegularityAllOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.mixedRegularityAllOrder

/-- info: 'JainFirst.Unconditional.StageRegularity.residualRegularMember' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.residualRegularMember

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : MixedRegularity G φ :=
  mixedRegularity G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : MixedRegularityOrder G φ :=
  mixedRegularityOrder G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : MixedRegularityAll G φ :=
  mixedRegularityAll G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : MixedRegularityAllOrder G φ :=
  mixedRegularityAllOrder G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : JointCentersExist G φ :=
  jointCentersExist G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : ResidualRegular G φ :=
  residualRegular G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : FrameConjugacy G φ :=
  frameConjugacy G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : StationaryRetainedRegular G φ :=
  stationaryRetainedRegular G φ

end JainFirst.Unconditional.StageRegularity
