module

public import JainFirst.Pairwise.GenericGraphCirculation
public import JainFirst.Pairwise.FiniteStageCountEndpoint

/-!
# The graph endpoint for finite counts in the generic circulation field

The actual generic field supplies the three-weight involution at every
vertex. The matrices count the entire finite native fibres directly in
that field. Constructing their geometric witnesses remains explicit.
-/

@[expose] public noncomputable section

open scoped BigOperators Classical

namespace JainFirst.Pairwise

/-- The remaining finite-count construction for the chosen generic graph field. -/
def GenericFiniteCountWitnessConstruction : Prop :=
  ∀ {V E : Type} [Fintype V] [Fintype E] [Nonempty E] (G : Graph V E),
    G.Loopless → G.Cubic → ∀ hb : G.Bridgeless,
    Nonempty (FiniteCountWitness G (GenericCirculation.circulation G hb))

/-- Finite native counts for the generic circulation suffice for Jain's first
conjecture, using the existing multigraph and cubic reductions. -/
theorem jainFirstConjecture_of_genericFiniteCountWitnesses
    (h : GenericFiniteCountWitnessConstruction) : JainFirstConjecture := by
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
