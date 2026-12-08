module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckFiniteRefinement

/-! The ancestor relation already settles compatibility with distant
charts, with older ancestors, and with other attachment branches. Only
an existing subtree rooted at the same ancestor point can require
further local incidence analysis. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4400000

/-- Transfer native compatibility through one actual chosen ancestor.
The only unresolved case is a previous child of precisely that same
ancestor at the very same finite attaching coordinate. -/
theorem finite_child_pair_from_ancestor
    {ι : Type*} {c : ι → ℕ → ℂ} {r : ι → ℕ → ℝ} {Z : ι → Finset ℂ}
    {i j k : ι} (hr : ∀ l n, r l n ≠ 0) (hOld : BubbleChartPair c r Z i j)
    {p : ℂ} (hZ : p ∈ Z i)
    (hPoint : Tendsto (fun n ↦ (c k n-c i n)/(r i n : ℂ)) atTop (𝓝 p))
    (hScale : Tendsto (fun n ↦ r k n/r i n) atTop (𝓝 0)) :
    BubbleChartPair c r Z j k ∨
      (p ∈ Z i ∧ Tendsto (fun n ↦ (c j n-c i n)/(r i n : ℂ)) atTop (𝓝 p) ∧
        Tendsto (fun n ↦ r j n/r i n) atTop (𝓝 0)) := by
  rcases hOld with hDist | ⟨q,hq,hOldPoint,hOldScale⟩ | ⟨q,hq,hOldPoint,hOldScale⟩
  · have h := distant_chart_stays_distant_from_finite_child (hr i) (hr k) hPoint hScale hDist
    exact Or.inl (.distant (h.congr fun n ↦ by rw [dist_comm]))
  · by_cases he : q = p
    · subst q
      exact Or.inr ⟨hZ,hOldPoint,hOldScale⟩
    · exact Or.inl (.distant
        (descendants_at_distinct_ancestor_points_distant (hr i) (hr k) he
          hOldPoint hPoint hOldScale hScale))
  · obtain ⟨hP,hS⟩ := finite_descendant_attachment_transitive (hr j) (hr i)
      hOldPoint hPoint hOldScale hScale
    exact Or.inl (.childRight q hq hP hS)

private theorem distant_affine_pair_has_no_finite_attachment
    {a b : ℕ → ℂ} {r s : ℕ → ℝ} (hr : ∀ n, r n ≠ 0) {p : ℂ}
    (hFar : Tendsto (fun n ↦ dist (a n) (b n) / max |r n| |s n|) atTop atTop)
    (hPoint : Tendsto (fun n ↦ (b n-a n)/(r n : ℂ)) atTop (𝓝 p)) : False := by
  have hNorm : Tendsto (fun n ↦ dist (a n) (b n) / |r n|) atTop (𝓝 ‖p‖) :=
    hPoint.norm.congr fun n ↦ by
      rw [norm_div,norm_real,Real.norm_eq_abs,← dist_eq_norm,dist_comm]
  obtain ⟨n,hB,hF⟩ := ((hNorm.eventually (gt_mem_nhds (lt_add_one ‖p‖))).and
    (hFar.eventually_ge_atTop (‖p‖+1))).exists
  have hLe : dist (a n) (b n) / max |r n| |s n| ≤ dist (a n) (b n) / |r n| :=
    div_le_div_of_nonneg_left dist_nonneg (abs_pos.2 (hr n)) (le_max_left _ _)
  exact (not_lt_of_ge (hF.trans hLe)) hB

private theorem inverse_signed_relative_scale_not_both_finite
    {r s : ℕ → ℝ} (hr : ∀ n, r n ≠ 0) (hs : ∀ n, s n ≠ 0) {b : ℝ}
    (hSmall : Tendsto (fun n ↦ s n/r n) atTop (𝓝 0))
    (hInv : Tendsto (fun n ↦ r n/s n) atTop (𝓝 b)) : False := by
  have h := hSmall.mul hInv
  rw [zero_mul] at h
  have hOne : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := h.congr fun n ↦ by
    field_simp [hr n,hs n]
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hOne)

/-- Once a physical pair is known to be compatible, it excludes
nonzero comparable-scale repetitions on every strict refinement.
This lets the finite insertion certificate reuse the settled branches. -/
theorem BubbleChartPair.excludes_nonzero_ratio
    {ι : Type*} {c : ι → ℕ → ℂ} {r : ι → ℕ → ℝ} {Z : ι → Finset ℂ} {i j : ι}
    (h : BubbleChartPair c r Z i j) (hr : ∀ k n, r k n ≠ 0)
    {p : ℂ} {ratio : ℝ} (hNZ : ratio ≠ 0)
    (hPoint : Tendsto (fun n ↦ (c j n-c i n)/(r i n : ℂ)) atTop (𝓝 p))
    (hScale : Tendsto (fun n ↦ r j n/r i n) atTop (𝓝 ratio)) : False := by
  rcases h with hFar | ⟨_,_,_,hs⟩ | ⟨_,_,_,hs⟩
  · exact distant_affine_pair_has_no_finite_attachment (hr i) hFar hPoint
  · exact hNZ (tendsto_nhds_unique hScale hs)
  · exact inverse_signed_relative_scale_not_both_finite (hr j) (hr i) hs hScale

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.finite_child_pair_from_ancestor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.finite_child_pair_from_ancestor

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.BubbleChartPair.excludes_nonzero_ratio' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.BubbleChartPair.excludes_nonzero_ratio
