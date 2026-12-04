module

public import JainFirst.Unconditional.StageRegularity.Assembly
public import JainFirst.Unconditional.StageRegularity.Centers.JointCenters
public import JainFirst.Unconditional.StageRegularity.Residual.Stratum
public import JainFirst.Unconditional.StageRegularity.Frame.ConjugacyCentred

/-!
# The action `mixed-regularity`: a member with onto stage derivatives

The three package statements of the plan are proved (`jointCentersExist`, `residualRegular`,
`frameConjugacy`); the checked assembly `mixedRegularity_of_packages` then gives the action with no
hypothesis: for generic axes, every local packet, every weight of all members and every member `P₀`
there is a member `P`, equal to `P₀` off the height stages, such that the linearization of the
retained section of every nonstationary strip of every stage `s ≠ ∅` is onto.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageRegularity

/-- **Action `mixed-regularity`** (nonstationary strips; statement `MixedRegularity`). -/
theorem mixedRegularity {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : MixedRegularity G φ :=
  mixedRegularity_of_packages G φ (jointCentersExist G φ) (residualRegular G φ) (frameConjugacy G φ)

/-- The action along the order of choices of `SelectedWeightOrder`
(axes, cap, local selection, member). -/
theorem mixedRegularityOrder {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : MixedRegularityOrder G φ :=
  mixedRegularityOrder_of_packages G φ (jointCentersExist G φ) (residualRegular G φ)
    (frameConjugacy G φ)

end JainFirst.Unconditional.StageRegularity
