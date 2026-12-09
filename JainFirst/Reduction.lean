module

public import JainFirst.CubicReduction
public import JainFirst.FiniteFieldFlow
public import JainFirst.SphereIntersection

/-!
# Reduction of Jain's conjecture to the weighted intersection

The geometric intersection remains a premise. The checked graph argument constructs
the common weights and uses the intersection to obtain a flow on the original graph.
-/

@[expose] public section

open scoped BigOperators

namespace JainFirst

universe u v

/-- The intersection claim needed from the weighted Floer argument. Edge factors have
matching weights at the two ends, and the inverse weights sum to zero at every vertex. -/
def WeightedSphereIntersection : Prop :=
  ∀ {V E : Type v} [Fintype V] [Fintype E] [Nonempty E] (G : Graph V E),
    G.Loopless → G.Cubic →
    ∀ q : Dart E → (AlgebraicClosure (ZMod 2))ˣ,
      (∀ e, q (e, false) = q (e, true)) →
      (∀ v : V, letI := Fintype.ofFinite (G.Incident v)
        ∑ d : G.Incident v, (↑(q d.val) : AlgebraicClosure (ZMod 2))⁻¹ = 0) →
      (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty

/-- Given the weighted intersection, every finite bridgeless multigraph admits a unit-vector
flow. The reduction includes disconnected graphs, loops and parallel edges. -/
theorem jainFirst_of_weightedSphereIntersection (h : WeightedSphereIntersection.{v}) :
    JainFirstConjecture.{u, v} := by
  intro V E _ _ G hG
  refine G.exists_unitFlow_of_cubic hG ?_
  intro W F _ _ H hloop hdegree hbridge
  cases isEmpty_or_nonempty F with
  | inl hF =>
    let := hF
    exact ⟨fun f => isEmptyElim f, fun f => isEmptyElim f, fun _ => by simp [Graph.divergence]⟩
  | inr hF =>
    let := hF
    obtain ⟨q, hedge, hvertex⟩ := H.exists_compatible_sphereWeights hbridge
    exact H.sphereIntersection_iff.mp
      (h H hloop hdegree q hedge fun v => @hvertex v (Fintype.ofFinite (H.Incident v)))

end JainFirst
