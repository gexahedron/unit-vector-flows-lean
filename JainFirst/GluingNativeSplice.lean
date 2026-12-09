module

public import JainFirst.GluingSpliceComparison
public import JainFirst.StripGluingOperator

/-!
# Package A's comparisons in the actual GLU4 equation interface

The value/time-derivative comparisons of `GluingSpliceComparison` supply the two
almost-everywhere coefficient comparisons used by native correction. The base time
reading is the derivative of the actual pregluing, rather than independently chosen
data. Translations of completed component coefficients use the strip's proved
measure-preserving translations.
-/

public noncomputable section

open Function Filter MeasureTheory Set TauCeti
open TauCeti.Floer TauCeti.StripSobolev
open scoped ENNReal NNReal Topology

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The two actual GLU4 splice-comparison errors are constructed from package A's
bounded converging component readings and their actual coefficient realizations.
No independent base time reading or vanishing operator error is assumed. -/
theorem exists_stripEquation_splice_comparisons
    {A : ℝ → V → V →L[ℝ] V} {A' : ℝ → V → V →L[ℝ] V →L[ℝ] V}
    {G' : ℝ → V → V →L[ℝ] V} {K N : ℝ≥0} {B D : ℝ}
    (hA : ∀ t ∈ Icc (0 : ℝ) 1, LipschitzWith K (A t))
    (hA' : ∀ t ∈ Icc (0 : ℝ) 1, LipschitzWith N (A' t))
    (hG' : ∀ t ∈ Icc (0 : ℝ) 1, LipschitzWith N (G' t))
    (hK : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, ‖A' t y‖ ≤ K)
    {u v : ℝ × ℝ → V} {x : ℝ → V}
    (hx : ContDiff ℝ 1 x) (hu : ContDiff ℝ 1 u) (hv : ContDiff ℝ 1 v)
    (hBu : ∀ s t, t ∈ Icc (0 : ℝ) 1 →
      ‖(u (s, t), fderiv ℝ u (s, t) (0, 1)) - (x t, deriv x t)‖ ≤ B)
    (hBv : ∀ s t, t ∈ Icc (0 : ℝ) 1 →
      ‖(v (s, t), fderiv ℝ v (s, t) (0, 1)) - (x t, deriv x t)‖ ≤ B)
    (hD : ∀ t ∈ Icc (0 : ℝ) 1, ‖deriv x t‖ ≤ D)
    (hlimu : TendstoUniformlyOn
      (fun s t ↦ (u (s, t), fderiv ℝ u (s, t) (0, 1)))
      (fun t ↦ (x t, deriv x t)) atTop (Icc 0 1))
    (hlimv : TendstoUniformlyOn
      (fun s t ↦ (v (s, t), fderiv ℝ v (s, t) (0, 1)))
      (fun t ↦ (x t, deriv x t)) atBot (Icc 0 1))
    (U W : Lp (V × V × V →L[ℝ] V) ∞ stripMeasure)
    (hU : U =ᵐ[stripMeasure] fun z ↦ quasilinearJetCoefficient
      (A z.2 (u z)) (A' z.2 (u z)) (G' z.2 (u z)) (fderiv ℝ u z (0, 1)))
    (hW : W =ᵐ[stripMeasure] fun z ↦ quasilinearJetCoefficient
      (A z.2 (v z)) (A' z.2 (v z)) (G' z.2 (v z)) (fderiv ℝ v z (0, 1))) :
    ∃ ε : ℝ → ℝ, (∀ R, 0 ≤ ε R) ∧ Tendsto ε atTop (𝓝 0) ∧
      (∀ R, ∀ᵐ z ∂stripMeasure, |neckCutoff R z.1| *
        ‖quasilinearJetCoefficient (A z.2 (preglue x u v R z))
          (A' z.2 (preglue x u v R z)) (G' z.2 (preglue x u v R z))
          (fderiv ℝ (preglue x u v R) z (0, 1)) - U (z + (R, 0))‖ ≤ ε R) ∧
      (∀ R, ∀ᵐ z ∂stripMeasure, |1 - neckCutoff R z.1| *
        ‖quasilinearJetCoefficient (A z.2 (preglue x u v R z))
          (A' z.2 (preglue x u v R z)) (G' z.2 (preglue x u v R z))
          (fderiv ℝ (preglue x u v R) z (0, 1)) - W (z + (-R, 0))‖ ≤ ε R) := by
  obtain ⟨ε, hn, ht, hcomp⟩ := exists_weighted_quasilinear_preglue_comparisons
    (u := u) (du := fun z ↦ fderiv ℝ u z (0, 1))
    (v := v) (dv := fun z ↦ fderiv ℝ v z (0, 1)) (x := x) (dx := deriv x)
    hA hA' hG' hK hBu hBv hD hlimu hlimv
  refine ⟨ε, hn, ht, ?_, ?_⟩
  · intro R
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc),
      (measurePreserving_add_strip R).quasiMeasurePreserving.ae_eq_comp hU] with z hz hUz
    rcases z with ⟨s, t⟩
    simp only [comp_apply] at hUz
    rw [hUz, fderiv_preglue_time hx hu hv R s t]
    simpa only [Prod.mk_add_mk, add_zero] using (hcomp R s t hz.2).1
  · intro R
    filter_upwards [ae_restrict_mem (MeasurableSet.univ.prod measurableSet_Icc),
      (measurePreserving_add_strip (-R)).quasiMeasurePreserving.ae_eq_comp hW] with z hz hWz
    rcases z with ⟨s, t⟩
    simp only [comp_apply] at hWz
    rw [hWz, fderiv_preglue_time hx hu hv R s t]
    simpa only [Prod.mk_add_mk, add_zero, sub_eq_add_neg] using (hcomp R s t hz.2).2

end JainFirst.StripGluing
