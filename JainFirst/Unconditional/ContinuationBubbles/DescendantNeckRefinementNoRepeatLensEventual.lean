module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantNeckRefinementNoRepeatLensPacking
public import JainFirst.Unconditional.ContinuationBubbles.PhysicalScaleTree

/-! A strict reindexing cannot create an ancestor in an already
separated finite packing. This version uses the genuine physical
nonzero scales only eventually, as supplied by the old packing. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

/-- Every finite attached ancestor detected on a common refinement was
already an ancestor on the original sequence. -/
theorem nativeAffineParent_of_strict_refine
    {ι : Type*} {c : ι → ℕ → ℂ} {r : ι → ℕ → ℝ} {Z : ι → Finset ℂ} {i j : ι}
    (hr : ∀ k, ∀ᶠ n in atTop, r k n ≠ 0)
    (hPair : i ≠ j → BubbleChartPair c r Z i j) {τ : ℕ → ℕ} (hτ : StrictMono τ)
    (h : NativeAffineParent (fun k ↦ c k ∘ τ) (fun k ↦ r k ∘ τ) Z i j) :
    NativeAffineParent c r Z i j := by
  have hT := hτ.tendsto_atTop
  obtain ⟨q,hq,hPt,hSc⟩ := h
  have hScale : Tendsto (fun n ↦ r i (τ n)/r j (τ n)) atTop (𝓝 0) := hSc
  have hi' := hT.eventually (hr i)
  have hj' := hT.eventually (hr j)
  by_cases hij : i = j
  · subst j
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) :=
      hScale.congr' (hi'.mono fun n hn ↦ div_self hn)
    exact (one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)).elim
  rcases hPair hij with hFar | ⟨p,hp,hP,hs⟩ | ⟨p,hp,hP,hs⟩
  · exfalso
    have hDist : Tendsto (fun n ↦ dist (c j (τ n)) (c i (τ n)) /
        max |r j (τ n)| |r i (τ n)|) atTop atTop :=
      (hFar.comp hT).congr fun n ↦ by simp only [Function.comp_apply]; rw [dist_comm,max_comm]
    have hNorm : Tendsto (fun n ↦ dist (c j (τ n)) (c i (τ n)) / |r j (τ n)|) atTop (𝓝 ‖q‖) :=
      hPt.norm.congr fun n ↦ by
        simp only [Function.comp_apply]
        rw [norm_div,norm_real,Real.norm_eq_abs,← dist_eq_norm,dist_comm]
    obtain ⟨n,⟨hn,hn'⟩,hNZ⟩ := (((hNorm.eventually (gt_mem_nhds (lt_add_one ‖q‖))).and
      (hDist.eventually_ge_atTop (‖q‖+1))).and hj').exists
    have hLe : dist (c j (τ n)) (c i (τ n)) / max |r j (τ n)| |r i (τ n)| ≤
        dist (c j (τ n)) (c i (τ n)) / |r j (τ n)| :=
      div_le_div_of_nonneg_left dist_nonneg (abs_pos.2 hNZ) (le_max_left _ _)
    exact (not_lt_of_ge (hn'.trans hLe)) hn
  · exfalso
    have hMul := hScale.mul (hs.comp hT)
    rw [mul_zero] at hMul
    have h1 : Tendsto (fun _ : ℕ ↦ (1 : ℝ)) atTop (𝓝 0) := by
      apply hMul.congr'
      filter_upwards [hi',hj'] with n hi hj
      change r i (τ n)/r j (τ n) * (r j (τ n)/r i (τ n)) = 1
      field_simp
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h1)
  · exact ⟨p,hp,hP,hs⟩

/-- The exact adjacent-lens rate premise is stable under any strict
original refinement, even if some discarded old scales were zero. -/
theorem intermediate_lens_ancestor_rates_refine_eventual
    {ι : Type*} {c : ι → ℕ → ℂ} {r : ι → ℕ → ℝ} {Z : ι → Finset ℂ}
    (inner : ι) {d : ℕ → ℝ} (hr : ∀ j, ∀ᶠ n in atTop, r j n ≠ 0)
    (hPairs : ∀ j, inner ≠ j → BubbleChartPair c r Z inner j)
    (hAdjacent : ∀ j p, p ∈ Z j →
      Tendsto (fun n ↦ (c inner n-c j n)/(r j n : ℂ)) atTop (𝓝 p) →
      Tendsto (fun n ↦ r inner n/r j n) atTop (𝓝 0) →
      Tendsto (fun n ↦ d n/r j n) atTop (𝓝 0))
    {τ : ℕ → ℕ} (hτ : StrictMono τ) (i : ι) (p : ℂ) (hp : p ∈ Z i)
    (hPt : Tendsto (fun n ↦ (c inner (τ n)-c i (τ n))/(r i (τ n) : ℂ)) atTop (𝓝 p))
    (hSc : Tendsto (fun n ↦ r inner (τ n)/r i (τ n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ d (τ n)/r i (τ n)) atTop (𝓝 0) := by
  obtain ⟨q,hq,hQ,hSmall⟩ := nativeAffineParent_of_strict_refine hr (hPairs i) hτ ⟨p,hp,hPt,hSc⟩
  exact (hAdjacent i q hq hQ hSmall).comp hτ.tendsto_atTop

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.nativeAffineParent_of_strict_refine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.nativeAffineParent_of_strict_refine

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.intermediate_lens_ancestor_rates_refine_eventual' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.intermediate_lens_ancestor_rates_refine_eventual
