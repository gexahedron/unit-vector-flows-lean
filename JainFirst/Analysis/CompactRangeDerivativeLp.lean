module

public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Basic
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.MeasureTheory.Integral.IntegrableOn

/-! Directional derivative integrability under a smooth finite-dimensional formula. -/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ContDiff ENNReal

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

/-- A smooth outer formula preserves Lp control of a directional derivative
when its inner map stays in a compact set. The other derivatives of the
inner map need not be integrable. -/
theorem memLp_fderiv_comp_apply_of_compact_range
    (f : E → F) (hf : ContDiff ℝ ∞ f)
    (u : ℝ × ℝ → E) (Ω : Set (ℝ × ℝ)) (hΩ : IsOpen Ω)
    (hu : ContDiffOn ℝ 1 u Ω) (K : Set E) (hK : IsCompact K)
    (huK : MapsTo u Ω K) (a : ℝ × ℝ) (p : ℝ≥0∞)
    (hdu : MemLp (fun z ↦ fderiv ℝ u z a) p (volume.restrict Ω)) :
    MemLp (fun z ↦ fderiv ℝ (f ∘ u) z a) p (volume.restrict Ω) := by
  have hdf : Continuous (fderiv ℝ f) := hf.continuous_fderiv (by simp)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn hdf.continuousOn
  have hc : ContDiffOn ℝ 1 (f ∘ u) Ω := (hf.of_le (by simp)).comp_contDiffOn hu
  have hdc : ContinuousOn (fun z ↦ fderiv ℝ (f ∘ u) z a) Ω :=
    (hc.continuousOn_fderiv_of_isOpen hΩ le_rfl).clm_apply continuousOn_const
  have hm := hdc.aestronglyMeasurable (μ := volume) hΩ.measurableSet
  apply (hdu.norm.const_mul C).of_le hm
  filter_upwards [ae_restrict_mem hΩ.measurableSet] with z hz
  have hz' := (hu.differentiableOn one_ne_zero).differentiableAt (hΩ.mem_nhds hz)
  rw [fderiv_comp z (hf.differentiable (by simp) (u z)) hz', ContinuousLinearMap.comp_apply]
  exact ((ContinuousLinearMap.le_opNorm _ _).trans
    (mul_le_mul_of_nonneg_right (hC (u z) (huK hz)) (norm_nonneg _))).trans (le_abs_self _)

end JainFirst.Analysis
