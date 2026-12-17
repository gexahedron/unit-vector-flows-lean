module

public import JainFirst.StripGluingSmooth
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Calculus.ContDiff.Comp

/-!
# Exponential end estimates in a prescribed common chart

Changing between two smooth centered charts multiplies the value-plus-first-derivative
end bound by a fixed positive constant. The estimates use derivatives within the closed
strip, exactly as `StripEndsc` does. In particular the two ends need not obtain the same
chart from the exponential decay theorem: either estimate can be moved to a chosen chart.
-/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false

local notation "S" => Set.prod (univ : Set ℝ) (Icc (0 : ℝ) 1)

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem exists_local_C1_bound {g : V → W} (hg : ContDiffAt ℝ 1 g 0)
    (hg₀ : g 0 = 0) :
    ∃ B > 0, ∃ r > 0, ∀ y ∈ ball (0 : V) r,
      DifferentiableAt ℝ g y ∧ ‖g y‖ ≤ B * ‖y‖ ∧ ‖fderiv ℝ g y‖ ≤ B := by
  let B := ‖fderiv ℝ g 0‖ + 1
  have hB : 0 < B := by dsimp [B]; positivity
  have hdiff : ∀ᶠ y in 𝓝 (0 : V), DifferentiableAt ℝ g y :=
    (hg.eventually (by simp)).mono fun _ h ↦ h.differentiableAt one_ne_zero
  have hbound : ∀ᶠ y in 𝓝 (0 : V), ‖fderiv ℝ g y‖ < B :=
    (hg.continuousAt_fderiv one_ne_zero).norm.eventually
      (gt_mem_nhds (by dsimp [B]; linarith))
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.mp (hdiff.and hbound)
  refine ⟨B, hB, r, hr, fun y hy ↦ ⟨(hball hy).1, ?_, (hball hy).2.le⟩⟩
  have h := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun x hx ↦ (hball hx).1) (fun x hx ↦ (hball hx).2.le)
    (convex_ball (0 : V) r) (mem_ball_self hr) hy
  simpa only [hg₀, sub_zero] using h

private theorem eventually_comp_C1_bound {g : V → W} (hg : ContDiffAt ℝ 1 g 0)
    (hg₀ : g 0 = 0) {f : ℝ × ℝ → V} {ℓ : Filter ℝ}
    (hlim : Tendsto f (ℓ ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 0))
    (hdf : ∀ᶠ s in ℓ, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ f S (s, t)) :
    ∃ B > 0, ∀ᶠ s in ℓ, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖(g ∘ f) (s, t)‖ + ‖fderivWithin ℝ (g ∘ f) S (s, t)‖ ≤
        B * (‖f (s, t)‖ + ‖fderivWithin ℝ f S (s, t)‖) := by
  obtain ⟨B, hB, r, hr, hlocal⟩ := exists_local_C1_bound hg hg₀
  refine ⟨B, hB, ?_⟩
  filter_upwards [hdf, eventually_prod_principal_iff.mp
    (hlim.eventually (ball_mem_nhds (0 : V) hr))] with s hd hs
  intro t ht
  have h := hlocal _ (hs t ht)
  have hderiv := (h.1.hasFDerivAt.comp_hasFDerivWithinAt (s, t)
    (hd t ht).hasFDerivWithinAt).fderivWithin
      ((uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one) _ ⟨mem_univ _, ht⟩)
  have hnorm : ‖fderivWithin ℝ (g ∘ f) S (s, t)‖ ≤
      B * ‖fderivWithin ℝ f S (s, t)‖ := by
    rw [hderiv]
    exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_right h.2.2 (norm_nonneg _))
  change ‖g (f (s, t))‖ + _ ≤ _
  nlinarith [h.2.1]

section Charts

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M]
  [ChartedSpace H M]

/-- The coordinate `C¹` size of a converging strip end in any second centered smooth chart
is eventually bounded by a fixed constant times its size in the first chart.
Both first derivatives are taken within the closed strip. -/
theorem eventually_changeChart_C1_le
    (χ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞) {a : M}
    (hχ : a ∈ χ.source) (hψ : a ∈ ψ.source) (hχ₀ : χ a = 0) (hψ₀ : ψ a = 0)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u
      (univ ×ˢ Icc (0 : ℝ) 1)) {ℓ : Filter ℝ}
    (hlim : Tendsto u (ℓ ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 a)) :
    ∃ B > 0, ∀ᶠ s in ℓ, ∀ t ∈ Icc (0 : ℝ) 1,
      u (s, t) ∈ ψ.source ∧
      ‖ψ (u (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ u) S (s, t)‖ ≤
        B * (‖χ (u (s, t))‖ + ‖fderivWithin ℝ (χ ∘ u) S (s, t)‖) := by
  have hzero : (0 : V) ∈ χ.target := hχ₀ ▸ χ.map_source hχ
  have hinv : χ.symm 0 = a := by
    rw [← hχ₀, PartialDiffeomorph.symm_toPartialEquiv]
    exact χ.left_inv hχ
  let g : V → W := ψ ∘ χ.symm
  have hg : ContDiffAt ℝ 1 g 0 := by
    have h₁ : ContMDiffAt 𝓘(ℝ, V) I 1 χ.symm 0 :=
      (χ.symm.contMDiffOn.of_le (by simp)).contMDiffAt (χ.open_target.mem_nhds hzero)
    have h₂ : ContMDiffAt I 𝓘(ℝ, W) 1 ψ a :=
      (ψ.contMDiffOn.of_le (by simp)).contMDiffAt (ψ.open_source.mem_nhds hψ)
    rw [← hinv] at h₂
    exact (h₂.comp 0 h₁).contDiffAt
  have hg₀ : g 0 = 0 := by simp only [g, comp_apply, hinv, hψ₀]
  have hlimχ : Tendsto (χ ∘ u) (ℓ ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 (0 : V)) := by
    rw [← hχ₀]
    exact ((χ.contMDiffOn.contMDiffAt (χ.open_source.mem_nhds hχ)).continuousAt.tendsto).comp
      hlim
  have hχend := eventually_prod_principal_iff.mp
    (hlim.eventually (χ.open_source.mem_nhds hχ))
  have hψend := eventually_prod_principal_iff.mp
    (hlim.eventually (ψ.open_source.mem_nhds hψ))
  have hdiff : ∀ᶠ s in ℓ, ∀ t ∈ Icc (0 : ℝ) 1,
      DifferentiableWithinAt ℝ (χ ∘ u) S (s, t) := by
    filter_upwards [hχend] with s hs
    intro t ht
    exact ((χ.mdifferentiableAt (by simp) (hs t ht)).comp_mdifferentiableWithinAt (s, t)
      (hu.mdifferentiableOn one_ne_zero (s, t) ⟨mem_univ _, ht⟩)).differentiableWithinAt
  obtain ⟨B, hB, hbound⟩ := eventually_comp_C1_bound hg hg₀ hlimχ hdiff
  refine ⟨B, hB, ?_⟩
  filter_upwards [hbound, hχend, hψend] with s hs hsχ hsψ
  intro t ht
  have hz : (s, t) ∈ S := ⟨mem_univ _, ht⟩
  have heq : (g ∘ (χ ∘ u)) =ᶠ[𝓝[S] (s, t)] (ψ ∘ u) := by
    filter_upwards [(hu.continuousOn (s, t) hz).eventually
      (χ.open_source.mem_nhds (hsχ t ht))] with z hzχ
    change ψ (χ.symm (χ (u z))) = ψ (u z)
    rw [PartialDiffeomorph.symm_toPartialEquiv, χ.left_inv hzχ]
  refine ⟨hsψ t ht, ?_⟩
  have h := hs t ht
  rw [heq.fderivWithin_eq_of_mem hz, heq.self_of_nhdsWithin hz] at h
  exact h

/-- An exponential `C¹` end bound, such as those of `StripEndsc`, survives passage to a
prescribed common centered chart. The function `rate` permits either end sign. -/
theorem exists_exp_end_bound_changeChart
    (χ : PartialDiffeomorph I 𝓘(ℝ, V) M V ∞)
    (ψ : PartialDiffeomorph I 𝓘(ℝ, W) M W ∞) {a : M}
    (hχ : a ∈ χ.source) (hψ : a ∈ ψ.source) (hχ₀ : χ a = 0) (hψ₀ : ψ a = 0)
    {u : ℝ × ℝ → M} (hu : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I 1 u
      (univ ×ˢ Icc (0 : ℝ) 1)) {ℓ : Filter ℝ}
    (hlim : Tendsto u (ℓ ×ˢ 𝓟 (Icc (0 : ℝ) 1)) (𝓝 a))
    {C : ℝ} (hC : 0 < C) (rate : ℝ → ℝ)
    (hdecay : ∀ᶠ s in ℓ, ∀ t ∈ Icc (0 : ℝ) 1,
      ‖χ (u (s, t))‖ + ‖fderivWithin ℝ (χ ∘ u) S (s, t)‖ ≤ C * Real.exp (rate s)) :
    ∃ A > 0, ∀ᶠ s in ℓ, ∀ t ∈ Icc (0 : ℝ) 1, u (s, t) ∈ ψ.source ∧
      ‖ψ (u (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ u) S (s, t)‖ ≤ A * Real.exp (rate s) := by
  obtain ⟨B, hB, hbound⟩ := eventually_changeChart_C1_le χ ψ hχ hψ hχ₀ hψ₀ hu hlim
  refine ⟨B * C, mul_pos hB hC, ?_⟩
  filter_upwards [hbound, hdecay] with s hs hd
  intro t ht
  exact ⟨(hs t ht).1, (hs t ht).2.trans
    ((mul_le_mul_of_nonneg_left (hd t ht) hB.le).trans_eq (mul_assoc _ _ _).symm)⟩

end Charts

end JainFirst.StripGluing
