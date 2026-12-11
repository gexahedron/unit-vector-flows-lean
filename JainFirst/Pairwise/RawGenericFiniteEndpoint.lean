module

public import JainFirst.Pairwise.GenericFiniteEndpoint
public import JainFirst.Pairwise.RawFiniteStageCountEndpoint

/-!
# Jain's first conjecture from the reduced original finite-count input

Use the same generic graph circulation and the same native finite stage
counts as the existing endpoint. Only the unused global square-zero
requirement is removed. The local vertex curvature calculation and the
construction of the actual edge comparisons are not asserted here.
-/

@[expose] public noncomputable section

open scoped BigOperators Classical

namespace JainFirst.Pairwise

/-- The actual selected native count construction required by the reduced
graph route. The coefficient field and circulation are unchanged. -/
def RawGenericFiniteCountWitnessConstruction : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [Nonempty E] (G : Graph V E),
    G.Loopless → G.Cubic → ∀ hb : G.Bridgeless,
    Nonempty (RawFiniteCountWitness G (GenericCirculation.circulation G hb))

/-- The older construction implies the reduced one by forgetting only the
stage-square field; it selects no new data or weights. -/
theorem GenericFiniteCountWitnessConstruction.toRaw
    (h : GenericFiniteCountWitnessConstruction) :
    RawGenericFiniteCountWitnessConstruction := by
  intro V E _ _ _ G hl hc hb
  obtain ⟨W⟩ := h G hl hc hb
  exact ⟨W.toRawFiniteCountWitness⟩

/-- The reduced original finite-count construction suffices for Jain's
first conjecture, using the same loop and cubic reductions. -/
theorem jainFirstConjecture_of_rawGenericFiniteCountWitnesses
    (h : RawGenericFiniteCountWitnessConstruction) : JainFirstConjecture := by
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
