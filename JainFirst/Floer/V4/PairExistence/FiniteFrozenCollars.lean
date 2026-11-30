module

public import Mathlib.Topology.Connected.Basic
public import Mathlib.Topology.MetricSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
public import Mathlib.Topology.Separation.Hausdorff

/-! Disjoint closed neighbourhoods and connected sets contained in their union. -/

public section

open Filter Function Metric Set Topology

namespace JainFirst.Floer.V4

/-- Finitely many distinct centres have positive closed-ball neighbourhoods
that lie in the prescribed chart sources and are pairwise disjoint. -/
theorem exists_finite_disjoint_closedBall_collars {ι M : Type} [Finite ι] [MetricSpace M]
    (c : ι → M) (hc : Injective c) (U : ι → Set M) (hU : ∀ i, U i ∈ 𝓝 (c i)) :
    ∃ r : ι → ℝ, (∀ i, 0 < r i) ∧ (∀ i, closedBall (c i) (r i) ⊆ U i) ∧
      Pairwise (fun i j ↦ Disjoint (closedBall (c i) (r i)) (closedBall (c j) (r j))) := by
  obtain ⟨W, hW, hd⟩ := (finite_range c).t2_separation
  have hball (i : ι) : ∃ r : ℝ, 0 < r ∧ closedBall (c i) r ⊆ W (c i) ∩ U i := by
    have hn := inter_mem ((hW (c i)).2.mem_nhds (hW (c i)).1) (hU i)
    obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.1 hn
    exact ⟨r / 2, half_pos hr, (closedBall_subset_ball (half_lt_self hr)).trans hsub⟩
  choose r hr hsub using hball
  refine ⟨r, hr, fun i ↦ (hsub i).trans inter_subset_right, ?_⟩
  intro i j hij
  exact (hd (mem_range_self i) (mem_range_self j) (fun he ↦ hij (hc he))).mono
    ((hsub i).trans inter_subset_left) ((hsub j).trans inter_subset_left)

/-- A nonempty preconnected subset of a finite disjoint union of closed sets
lies in one member. -/
theorem exists_subset_of_preconnected_subset_finite_closed_union {ι M : Type}
    [Finite ι] [TopologicalSpace M] {s : Set M} (hs : IsPreconnected s)
    (hsne : s.Nonempty) (B : ι → Set M) (hB : ∀ i, IsClosed (B i))
    (hd : Pairwise fun i j ↦ Disjoint (B i) (B j))
    (hsub : s ⊆ ⋃ i, B i) : ∃ i, s ⊆ B i := by
  obtain ⟨x, hx⟩ := hsne
  obtain ⟨i, hxi⟩ := mem_iUnion.1 (hsub hx)
  let K := ⋃ j : {j // j ≠ i}, B j.val
  have hK : IsClosed K := isClosed_iUnion_of_finite fun j ↦ hB j.val
  have hdK : Disjoint (B i) K := by
    rw [Set.disjoint_iUnion_right]
    exact fun j ↦ hd j.property.symm
  have hcover : s ⊆ B i ∪ K := by
    intro y hy
    obtain ⟨j, hj⟩ := mem_iUnion.1 (hsub hy)
    by_cases hji : j = i
    · exact Or.inl (hji ▸ hj)
    · exact Or.inr (mem_iUnion.2 ⟨⟨j, hji⟩, hj⟩)
  refine ⟨i, fun y hy ↦ (hcover hy).resolve_right ?_⟩
  intro hyK
  obtain ⟨z, _, hzi, hzK⟩ := isPreconnected_closed_iff.1 hs _ _ (hB i) hK
    hcover ⟨x, hx, hxi⟩ ⟨y, hy, hyK⟩
  exact Set.disjoint_left.1 hdK hzi hzK

end JainFirst.Floer.V4
