module

public import JainFirst.StripEndEnergy
import all JainFirst.StripEndEnergy
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# Energy of a strip neck from its two end slices

In a fixed simultaneous symplectic chart, Stokes' formula computes the area of a neck
from its two slice actions. The resulting bound has no factor depending on neck length.
In particular, uniform exponential C¹ bounds at the cuts imply vanishing neck area.

The chart confinement and uniform endpoint estimates for a sequence of necks are explicit
hypotheses. Exponential convergence of each individual complete strip does not by itself
give those uniform estimates. The finite-window Stokes theorem reused here assumes an
ambient C² extension at the sides of the window.
-/

public noncomputable section

open Filter MeasureTheory Set TauCeti
open scoped Topology

namespace JainFirst.StripCompactness

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [FiniteDimensional ℝ V]

/-- A slice action is bounded by the product of its value and speed bounds. The unit
interval has length one. This estimate also holds when the integral is undefined. -/
theorem abs_sliceAction_le {σ : SymplecticForm V} {v : ℝ → V} {A B : ℝ}
    (hA : 0 ≤ A)
    (hv : ∀ t ∈ Icc (0 : ℝ) 1, ‖v t‖ ≤ A)
    (hd : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv v t‖ ≤ B) :
    |stripSliceAction σ v| ≤ ‖σ.toBilinForm.toContinuousBilinearMap‖ * A * B / 2 := by
  let C := σ.toBilinForm.toContinuousBilinearMap
  have hbound : ∀ t ∈ Icc (0 : ℝ) 1, ‖σ (v t) (deriv v t)‖ ≤ ‖C‖ * A * B := by
    intro t ht
    change ‖C (v t) (deriv v t)‖ ≤ _
    exact (C.le_opNorm₂ _ _).trans (by gcongr; exact hv t ht; exact hd t ht)
  have hInt := norm_setIntegral_le_of_norm_le_const_ae
    (μ := (volume : Measure ℝ)) (f := fun t ↦ σ (v t) (deriv v t))
    (C := ‖C‖ * A * B) (by simp : volume (Icc (0 : ℝ) 1) < ⊤)
    (ae_restrict_of_forall_mem measurableSet_Icc hbound)
  simp only [Real.volume_real_Icc, sub_zero, max_eq_left zero_le_one, mul_one,
    Real.norm_eq_abs] at hInt
  rw [stripSliceAction, abs_mul, abs_of_nonneg (by norm_num : 0 ≤ (1 : ℝ) / 2)]
  dsimp only [C] at hInt
  linarith

/-- The neck area bound depends only on its end slices, even for arbitrarily long necks.
The two boundary planes need only be isotropic for this Stokes argument. -/
theorem abs_neck_area_le {σ : SymplecticForm V} {u : ℝ × ℝ → V}
    {L₀ L₁ : Submodule ℝ V} {a b q : ℝ} (hab : a ≤ b) (hq : 0 ≤ q)
    (hu : ∀ z ∈ Icc a b ×ˢ Icc (0 : ℝ) 1, ContDiffAt ℝ 2 u z)
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hu₀ : ∀ s ∈ Icc a b, u (s, 0) ∈ L₀)
    (hu₁ : ∀ s ∈ Icc a b, u (s, 1) ∈ L₁)
    (hleft : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (a, t)‖ + ‖deriv (fun r ↦ u (a, r)) t‖ ≤ q)
    (hright : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (b, t)‖ + ‖deriv (fun r ↦ u (b, r)) t‖ ≤ q) :
    |∫ z in Icc a b ×ˢ Icc (0 : ℝ) 1, stripAreaDensity σ u z| ≤
      ‖σ.toBilinForm.toContinuousBilinearMap‖ * q ^ 2 := by
  have hs {s : ℝ} (h : ∀ t ∈ Icc (0 : ℝ) 1,
      ‖u (s, t)‖ + ‖deriv (fun r ↦ u (s, r)) t‖ ≤ q) :
      |stripSliceAction σ (fun t ↦ u (s, t))| ≤
        ‖σ.toBilinForm.toContinuousBilinearMap‖ * q * q / 2 :=
    abs_sliceAction_le hq
      (fun t ht ↦ (le_add_of_nonneg_right (norm_nonneg _)).trans (h t ht))
      (fun t ht ↦ (le_add_of_nonneg_left (norm_nonneg _)).trans (h t ht))
  rw [integral_stripAreaDensity_eq_stripSliceAction_sub hab hu hL₀ hL₁ hu₀ hu₁]
  calc
    _ ≤ |stripSliceAction σ (fun t ↦ u (b, t))| +
        |stripSliceAction σ (fun t ↦ u (a, t))| := abs_sub _ _
    _ ≤ ‖σ.toBilinForm.toContinuousBilinearMap‖ * q * q / 2 +
        ‖σ.toBilinForm.toContinuousBilinearMap‖ * q * q / 2 :=
      add_le_add (hs hright) (hs hleft)
    _ = _ := by ring

/-- Uniformly small C¹ end slices imply zero limiting neck area. No restriction on the
lengths or their growth rate is imposed. The required uniformity is over the sequence. -/
theorem tendsto_neck_area_zero {σ : SymplecticForm V} {u : ℕ → ℝ × ℝ → V}
    {L₀ L₁ : Submodule ℝ V} {a b q : ℕ → ℝ}
    (hab : ∀ n, a n ≤ b n) (hq : ∀ n, 0 ≤ q n) (hqlim : Tendsto q atTop (𝓝 0))
    (hu : ∀ n z, z ∈ Icc (a n) (b n) ×ˢ Icc (0 : ℝ) 1 →
      ContDiffAt ℝ 2 (u n) z)
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hu₀ : ∀ n s, s ∈ Icc (a n) (b n) → u n (s, 0) ∈ L₀)
    (hu₁ : ∀ n s, s ∈ Icc (a n) (b n) → u n (s, 1) ∈ L₁)
    (hbound : ∀ᶠ n in atTop, ∀ s ∈ ({a n, b n} : Set ℝ),
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖u n (s, t)‖ + ‖deriv (fun r ↦ u n (s, r)) t‖ ≤ q n) :
    Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ Icc (0 : ℝ) 1,
      stripAreaDensity σ (u n) z) atTop (𝓝 0) := by
  have hlim : Tendsto (fun n ↦ ‖σ.toBilinForm.toContinuousBilinearMap‖ * q n ^ 2)
      atTop (𝓝 0) := by
    simpa using (hqlim.pow 2).const_mul (‖σ.toBilinForm.toContinuousBilinearMap‖)
  apply squeeze_zero_norm' _ hlim
  filter_upwards [hbound] with n hn
  simpa only [Real.norm_eq_abs] using abs_neck_area_le (hab n) (hq n)
    (hu n) hL₀ hL₁ (hu₀ n) (hu₁ n)
    (hn _ (by simp)) (hn _ (by simp))

/-- Uniform exponential C¹ bounds at cuts escaping along the ends imply vanishing neck
area. Applying individual-strip decay here requires a common chart and a common constant. -/
theorem tendsto_neck_area_zero_of_exp {σ : SymplecticForm V}
    {u : ℕ → ℝ × ℝ → V} {L₀ L₁ : Submodule ℝ V} {a b R : ℕ → ℝ} {C δ : ℝ}
    (hab : ∀ n, a n ≤ b n) (hC : 0 ≤ C) (hδ : 0 < δ)
    (hR : Tendsto R atTop atTop)
    (hu : ∀ n z, z ∈ Icc (a n) (b n) ×ˢ Icc (0 : ℝ) 1 →
      ContDiffAt ℝ 2 (u n) z)
    (hL₀ : σ.IsIsotropic L₀) (hL₁ : σ.IsIsotropic L₁)
    (hu₀ : ∀ n s, s ∈ Icc (a n) (b n) → u n (s, 0) ∈ L₀)
    (hu₁ : ∀ n s, s ∈ Icc (a n) (b n) → u n (s, 1) ∈ L₁)
    (hbound : ∀ᶠ n in atTop, ∀ s ∈ ({a n, b n} : Set ℝ),
      ∀ t ∈ Icc (0 : ℝ) 1,
        ‖u n (s, t)‖ + ‖deriv (fun r ↦ u n (s, r)) t‖ ≤
          C * Real.exp (-δ * R n)) :
    Tendsto (fun n ↦ ∫ z in Icc (a n) (b n) ×ˢ Icc (0 : ℝ) 1,
      stripAreaDensity σ (u n) z) atTop (𝓝 0) := by
  have hscale : Tendsto (fun n ↦ δ * R n) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos hδ).2 hR
  have hlim : Tendsto (fun n ↦ C * Real.exp (-δ * R n)) atTop (𝓝 0) := by
    simpa only [Function.comp_apply, neg_mul, mul_zero] using
      (Real.tendsto_exp_neg_atTop_nhds_zero.comp hscale).const_mul C
  exact tendsto_neck_area_zero hab (fun n ↦ mul_nonneg hC (Real.exp_nonneg _))
    hlim hu hL₀ hL₁ hu₀ hu₁ hbound

end JainFirst.StripCompactness
