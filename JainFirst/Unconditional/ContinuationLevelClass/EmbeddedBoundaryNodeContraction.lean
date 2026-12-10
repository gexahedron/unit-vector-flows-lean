module

public import JainFirst.Floer.StripDomain
public import TauCeti.Geometry.Manifold.LocallyFlat.Smooth

/-!
# Small node contractions for the actual embedded coefficient support

A smooth embedding of boundaryless manifolds has an actual local flat
chart. Affine contraction toward the node in that chart preserves its
linear slice. Shrinking the source ball keeps the entire contraction
inside any prescribed target neighborhood.

This is a topological construction for the literal embedded support.
It does not require that support to be Lagrangian or totally real, and it
does not require a symplectic form or an almost complex structure. In
particular, it applies to the enlarged moving coefficient cylinder.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.ContinuationLevelClass

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E H M F H' N : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [IM.Boundaryless]
  [MetricSpace M] [ChartedSpace H M]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H'] {IN : ModelWithCorners ℝ F H'} [IN.Boundaryless]
  [TopologicalSpace N] [ChartedSpace H' N]

/-- Every node of the actual smooth embedded support has arbitrarily
small ambient contractions that preserve that same support. No analytic
equation or Lagrangian condition enters this construction. -/
theorem exists_embeddedBoundary_node_contraction {j : N → M}
    (hj : Manifold.IsSmoothEmbedding IN IM ∞ j)
    {q : M} (hq : q ∈ range j) {η : ℝ} (hη : 0 < η) :
    ∃ (δ : ℝ), 0 < δ ∧ δ ≤ η ∧ ∃ T : C(ChordInterval × ball q δ, M),
      (∀ x, T (0, x) = x.val) ∧ (∀ x, T (1, x) = q) ∧
      (∀ τ x, x.val ∈ range j → T (τ, x) ∈ range j) ∧
      ∀ p, dist (T p) q < η := by
  obtain ⟨x₀, rfl⟩ := hq
  obtain ⟨f, hp, hf⟩ := (IsLocallyFlat.of_isSmoothEmbedding hj).exists_isSliceChart x₀
  let V := F × hj.isImmersion.complement
  let q := j x₀
  let c : V := f q
  have hc : c ∈ f.target := f.map_source hp
  have hInv : f.symm c = q := f.left_inv hp
  have hcS : c.2 = 0 := by
    have hs := (hf.mem_iff hp).1 (mem_range_self x₀)
    simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and] using hs
  have hInvCont : ContinuousAt f.symm c :=
    f.continuousOn_symm.continuousAt (f.open_target.mem_nhds hc)
  have hNear : f.target ∩ (f.symm ⁻¹' ball q η) ∈ 𝓝 c :=
    inter_mem (f.open_target.mem_nhds hc)
      (hInvCont.tendsto (hInv.symm ▸ ball_mem_nhds q hη))
  obtain ⟨r, hr, hR⟩ := Metric.mem_nhds_iff.1 hNear
  have hChartCont : ContinuousAt f.toFun q :=
    f.continuousOn.continuousAt (f.open_source.mem_nhds hp)
  have hNear' : f.source ∩ (f ⁻¹' ball c r) ∈ 𝓝 q :=
    inter_mem (f.open_source.mem_nhds hp) (hChartCont.tendsto (ball_mem_nhds c hr))
  obtain ⟨d, hd, hD⟩ := Metric.mem_nhds_iff.1 hNear'
  let δ := min d η
  have hδ : 0 < δ := lt_min hd hη
  have hRead (x : ball q δ) : x.val ∈ f.source ∧ f x.val ∈ ball c r :=
    hD (ball_subset_ball (min_le_left d η) x.property)
  let A (p : ChordInterval × ball q δ) : V :=
    c + (1 - (p.1 : ℝ)) • (f p.2.val - c)
  have hA (p : ChordInterval × ball q δ) : A p ∈ ball c r := by
    have hfc : ‖f p.2.val - c‖ < r := by
      simpa only [mem_ball, dist_eq_norm] using (hRead p.2).2
    rw [mem_ball, dist_eq_norm,
      show A p - c = (1 - (p.1 : ℝ)) • (f p.2.val - c) from by
        dsimp only [A]
        abel,
      norm_smul, Real.norm_of_nonneg (sub_nonneg.2 p.1.property.2)]
    exact (mul_le_of_le_one_left (norm_nonneg _)
      (by linarith only [p.1.property.1])).trans_lt hfc
  have hAtarget (p : ChordInterval × ball q δ) : A p ∈ f.target := (hR (hA p)).1
  have hChart : Continuous (fun x : ball q δ ↦ f x.val) :=
    (f.continuousOn.mono fun x hx ↦ (hRead ⟨x, hx⟩).1).domRestrict
  have hAc : Continuous A :=
    continuous_const.add ((continuous_const.sub
      (continuous_subtype_val.comp continuous_fst)).smul
      ((hChart.comp continuous_snd).sub continuous_const))
  let T : C(ChordInterval × ball q δ, M) :=
    ⟨fun p ↦ f.symm (A p), f.continuousOn_symm.comp_continuous hAc hAtarget⟩
  refine ⟨δ, hδ, min_le_right d η, T, ?_, ?_, ?_, ?_⟩
  · intro x
    change f.symm (c + (1 - ((0 : ChordInterval) : ℝ)) • (f x.val - c)) = x.val
    simp only [Set.Icc.coe_zero, sub_zero, one_smul]
    rw [show c + (f x.val - c) = f x.val from by abel]
    exact f.left_inv (hRead x).1
  · intro x
    change f.symm (c + (1 - ((1 : ChordInterval) : ℝ)) • (f x.val - c)) = q
    simpa only [Set.Icc.coe_one, sub_self, zero_smul, add_zero] using hInv
  · intro τ x hx
    have hxS : (f x.val).2 = 0 := by
      simpa only [mem_prod, mem_univ, mem_singleton_iff, true_and]
        using (hf.mem_iff (hRead x).1).1 hx
    have hAS : (A (τ, x)).2 = 0 := by
      change c.2 + (1 - (τ : ℝ)) • ((f x.val).2 - c.2) = 0
      rw [hcS, hxS, sub_self, smul_zero, add_zero]
    apply (hf.mem_iff (f.map_target (hAtarget (τ, x)))).2
    rw [f.right_inv (hAtarget (τ, x))]
    exact ⟨mem_univ _, hAS⟩
  · intro p
    exact (hR (hA p)).2

end JainFirst.Unconditional.ContinuationLevelClass

/-- info: 'JainFirst.Unconditional.ContinuationLevelClass.exists_embeddedBoundary_node_contraction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationLevelClass.exists_embeddedBoundary_node_contraction
