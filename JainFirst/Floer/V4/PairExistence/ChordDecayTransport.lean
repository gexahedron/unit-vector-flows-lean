module

public import JainFirst.Floer.V4.PairExistence.ChordDecayBootstrap
import Mathlib.Analysis.Calculus.ContDiff.Bounds
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Preservation of an end scale under time-dependent changes of chart

The chart error is the difference at the solution and at the limiting point.
After introducing a constant amplitude parameter, every spatial jet of this
difference vanishes at amplitude zero. The mean value bound therefore keeps
the full amplitude factor through the higher chain rule.
-/

public noncomputable section

open Function Metric Set TauCeti
open scoped ContDiff

namespace JainFirst.Floer.V4

variable {X V W : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

private theorem contDiff_iteratedFDeriv_parameter
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {F : ℝ → Y → W}
    (hF : ContDiff ℝ ∞ (uncurry F)) (k : ℕ) :
    ContDiff ℝ ∞ (fun p : ℝ × Y ↦ iteratedFDeriv ℝ k (F p.1) p.2) := by
  induction k with
  | zero =>
    simp only [iteratedFDeriv_zero_eq_comp, Function.comp_apply]
    exact (continuousMultilinearCurryFin0 ℝ Y W).symm.contDiff.comp hF
  | succ k ih =>
    have hC : ContDiff ℝ ∞ (uncurry
        (fun p : ℝ × Y ↦ fun y : Y ↦ iteratedFDeriv ℝ k (F p.1) y)) :=
      ih.comp ((contDiff_fst.comp contDiff_fst).prodMk contDiff_snd)
    have hd := hC.fderiv contDiff_snd (show (∞ : ℕ∞ω) + 1 ≤ ∞ by simp)
    simp only [iteratedFDeriv_succ_eq_comp_left, Function.comp_apply]
    exact (continuousMultilinearCurryLeftEquiv ℝ (fun _ : Fin (k + 1) ↦ Y) W).symm.contDiff.comp hd

omit [FiniteDimensional ℝ V] in
private theorem exists_iteratedFDeriv_scaled_difference_le
    {Φ : ℝ × V → W} (hΦ : ContDiff ℝ ∞ Φ) {K : Set (ℝ × V)} (hK : IsCompact K)
    (k : ℕ) :
    ∃ B ≥ (0 : ℝ), ∀ a ∈ Icc (0 : ℝ) 1, ∀ y ∈ K,
      ‖iteratedFDeriv ℝ k (fun x : ℝ × V ↦ Φ (x.1, a • x.2) - Φ (x.1, 0)) y‖ ≤ B * a := by
  let F (a : ℝ) (y : ℝ × V) := Φ (y.1, a • y.2) - Φ (y.1, 0)
  have hF : ContDiff ℝ ∞ (uncurry F) := by
    refine (hΦ.comp ?_).sub (hΦ.comp ?_)
    · exact (contDiff_fst.comp contDiff_snd).prodMk
        (contDiff_fst.smul (contDiff_snd.comp contDiff_snd))
    · exact (contDiff_fst.comp contDiff_snd).prodMk contDiff_const
  let D (p : ℝ × (ℝ × V)) := iteratedFDeriv ℝ k (F p.1) p.2
  have hD : ContDiff ℝ 1 D := (contDiff_iteratedFDeriv_parameter hF k).of_le (by simp)
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 1)).prod hK).exists_bound_of_continuousOn
    (hD.continuous_fderiv (by norm_num)).continuousOn
  refine ⟨max 0 B, le_max_left _ _, fun a ha y hy ↦ ?_⟩
  have hzero : F 0 = 0 := by funext z; simp [F]
  have hDy : D (0, y) = 0 := by
    change iteratedFDeriv ℝ k (F 0) y = 0
    rw [hzero, iteratedFDeriv_zero]
    rfl
  let Q := Icc (0 : ℝ) 1 ×ˢ ({y} : Set (ℝ × V))
  have hb : ∀ p ∈ Q, ‖fderiv ℝ D p‖ ≤ max 0 B := by
    rintro ⟨a, z⟩ ⟨ha, hz⟩
    rw [mem_singleton_iff] at hz
    change z = y at hz
    subst z
    exact (hB (a, y) ⟨ha, hy⟩).trans (le_max_right _ _)
  have hb' := Convex.norm_image_sub_le_of_norm_fderiv_le
    (fun p _ ↦ hD.differentiable (by simp) p) hb
    ((convex_Icc (0 : ℝ) 1).prod (convex_singleton y))
    (show (0, y) ∈ Q from ⟨left_mem_Icc.mpr zero_le_one, mem_singleton _⟩)
    (show (a, y) ∈ Q from ⟨ha, mem_singleton _⟩)
  have hp : ‖(a, y) - (0, y)‖ = a := by
    rw [Prod.mk_sub_mk, Prod.norm_def, sub_self, sub_zero, norm_zero, Real.norm_eq_abs,
      abs_of_nonneg ha.1, max_eq_left ha.1]
  rw [hDy, sub_zero, hp] at hb'
  exact hb'

/-- A smooth coordinate change depending on strip time preserves a common
small scale in each finite-order jet of the difference from the limit. -/
theorem exists_scaled_coordinate_iteratedFDerivWithin_le
    {S : Set X} (hS : UniqueDiffOn ℝ S) {Φ : ℝ × V → W} (hΦ : ContDiff ℝ ∞ Φ)
    {K : Set ℝ} (hK : IsCompact K) (k : ℕ) (B : ℝ) :
    ∃ C ≥ (0 : ℝ), ∀ {u : X → V} {t : X → ℝ} {x : X} {a : ℝ},
      ContDiffOn ℝ ∞ u S → ContDiffOn ℝ ∞ t S → x ∈ S → t x ∈ K → 0 < a → a ≤ 1 →
      (∀ i ≤ k, ‖iteratedFDerivWithin ℝ i u S x‖ ≤ B * a) →
      (∀ i ≤ k, ‖iteratedFDerivWithin ℝ i t S x‖ ≤ B) →
      ‖iteratedFDerivWithin ℝ k (fun z ↦ Φ (t z, u z) - Φ (t z, 0)) S x‖ ≤ C * a := by
  let L := K ×ˢ closedBall (0 : V) (max 0 B)
  have hL : IsCompact L := hK.prod (isCompact_closedBall _ _)
  obtain ⟨D, hD, hbound⟩ :
      ∃ D ≥ (0 : ℝ), ∀ a ∈ Icc (0 : ℝ) 1, ∀ y ∈ L, ∀ i ≤ k,
        ‖iteratedFDeriv ℝ i (fun x : ℝ × V ↦ Φ (x.1, a • x.2) - Φ (x.1, 0)) y‖ ≤
          D * a := by
    classical
    choose D hD₀ hD using fun j ↦ exists_iteratedFDeriv_scaled_difference_le hΦ hL j
    let d := ∑ i : Fin (k + 1), D i
    refine ⟨d, Finset.sum_nonneg (fun i _ ↦ hD₀ i), fun a ha z hz i hi ↦ ?_⟩
    let j : Fin (k + 1) := ⟨i, Nat.lt_succ_of_le hi⟩
    have hj : D i ≤ d := show D (j : ℕ) ≤ d from
      Finset.single_le_sum (f := fun j : Fin (k + 1) ↦ D (j : ℕ))
        (fun j _ ↦ hD₀ j) (Finset.mem_univ j)
    exact (hD i a ha z hz).trans (mul_le_mul_of_nonneg_right hj ha.1)
  let N := max 1 B
  have hN : 1 ≤ N := le_max_left _ _
  refine ⟨k.factorial * D * N ^ k, by positivity, ?_⟩
  intro u t x a hu ht hx htx ha ha₁ huj htj
  let v : X → V := a⁻¹ • u
  have hv : ContDiffOn ℝ ∞ v S := hu.const_smul _
  have hscale (z : X) : a • v z = u z := by
    simp [v, smul_smul, ha.ne']
  have hvj (i : ℕ) (hi : i ≤ k) : ‖iteratedFDerivWithin ℝ i v S x‖ ≤ B := by
    rw [show v = a⁻¹ • u from rfl, iteratedFDerivWithin_const_smul_apply
      ((hu x hx).of_le (by simp)) hS hx, norm_smul, Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr ha)]
    calc
      _ ≤ a⁻¹ * (B * a) := mul_le_mul_of_nonneg_left (huj i hi) (inv_nonneg.mpr ha.le)
      _ = _ := by field_simp [ha.ne']
  let f (z : X) := (t z, v z)
  let g (p : ℝ × V) := Φ (p.1, a • p.2) - Φ (p.1, 0)
  have hf : ContDiffOn ℝ ∞ f S := ht.prodMk hv
  have hg : ContDiff ℝ ∞ g :=
    (hΦ.comp (contDiff_fst.prodMk (contDiff_snd.const_smul _))).sub
      (hΦ.comp (contDiff_fst.prodMk contDiff_const))
  have hvx := hvj 0 (Nat.zero_le _)
  rw [norm_iteratedFDerivWithin_zero] at hvx
  have hfx : f x ∈ L := ⟨htx, mem_closedBall_zero_iff.mpr (hvx.trans (le_max_right _ _))⟩
  have h := norm_iteratedFDerivWithin_comp_le (x := x) (C := D * a) (D := N)
    hg.contDiffOn hf (by simp) uniqueDiffOn_univ hS (mapsTo_univ _ _) hx
    (fun i hi ↦ by
      rw [iteratedFDerivWithin_univ]
      exact hbound a ⟨ha.le, ha₁⟩ (f x) hfx i hi)
    (fun i hi hik ↦ by
      rw [show f = fun z ↦ (t z, v z) from rfl, iteratedFDerivWithin_prodMk
        (ht x hx) (hv x hx) hS hx (by simp), ContinuousMultilinearMap.opNorm_prod]
      exact ((max_le (htj i hik) (hvj i hik)).trans (le_max_right 1 B)).trans
        (le_self_pow₀ hN (by omega)))
  have he : g ∘ f = (fun z ↦ Φ (t z, u z) - Φ (t z, 0)) := by
    funext z
    change Φ (t z, a • v z) - Φ (t z, 0) = _
    rw [hscale]
  rw [he] at h
  convert h using 1
  ring

end JainFirst.Floer.V4
