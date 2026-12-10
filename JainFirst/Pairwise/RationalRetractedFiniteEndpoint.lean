module

public import JainFirst.Pairwise.RationalGraphCirculation
public import JainFirst.Pairwise.RetractedFiniteStageCountEndpoint

/-!
# The reduced native endpoint over one fixed rational function field

The coefficients are the graph circulations constructed in
`RationalGraphCirculation`, not an assumed coefficient table. The witness
retains the original finite ordinary stage counts and explicit retracted
auxiliary comparisons. Their geometric construction, including universal
local specialization, remains an explicit hypothesis.
-/

@[expose] public noncomputable section

open scoped BigOperators Classical

namespace JainFirst.Pairwise

/-- The remaining same-native-count construction for the actual one-variable
graph circulation and auxiliary selected endpoint comparisons. -/
def RationalRetractedFiniteCountWitnessConstruction : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [Nonempty E] (G : Graph V E),
    G.Loopless → G.Cubic → ∀ hb : G.Bridgeless,
    Nonempty (RetractedFiniteCountWitness G (RationalCirculation.circulation G hb))

/-- The one-variable circulation and reduced original finite-count input
suffice for Jain's first conjecture. -/
theorem jainFirstConjecture_of_rationalRetractedFiniteCountWitnesses
    (h : RationalRetractedFiniteCountWitnessConstruction) : JainFirstConjecture := by
  apply jainFirst_of_small
  intro V E _ _ G hb
  apply G.exists_unitFlow_of_cubic hb
  intro V E _ _ G hl hc hb
  cases isEmpty_or_nonempty E with
  | inl he =>
    let := he
    exact ⟨isEmptyElim, fun e ↦ isEmptyElim e, fun _ ↦ by simp [Graph.divergence]⟩
  | inr he =>
    let := he
    obtain ⟨W⟩ := h G hl hc hb
    exact G.sphereIntersection_iff.mp W.intersection

end JainFirst.Pairwise
