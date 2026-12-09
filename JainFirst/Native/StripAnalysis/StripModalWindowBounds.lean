module

public import JainFirst.Native.StripAnalysis.StripModeSlice
import all JainFirst.Native.StripAnalysis.StripModeSlice
import TauCeti.MeasureTheory.Function.Lp.Norm

/-! Uniform unit-window bounds exclude growing modes from the literal strip Lᵖ space. -/

public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5300000

local notation "Point" => (ℝ × ℝ)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)
local notation "ν" => (volume.restrict (Ioo (0 : ℝ) 1) : Measure ℝ)
local instance : IsProbabilityMeasure ν := ⟨by simp⟩

private theorem window_probability (a : ℝ) : IsProbabilityMeasure (volume.restrict (Ioo a (a + 1))) :=
  ⟨by simp [Real.volume_Ioo]⟩

/-- The absolute real modal coefficient has uniformly bounded L¹ mass on
unit longitudinal windows for every actual Lᵖ strip field, p ≥ 1. -/
theorem integral_norm_scalarStripModeSlice_unit_le {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Point → ℂ} (hf : MemLp f p μStrip) (k : ℤ) (a : ℝ) :
    ∫ s in Ioo a (a + 1), ‖scalarStripModeSlice k f s‖ ≤ (eLpNorm f p μStrip).toReal := by
  let μa : Measure ℝ := volume.restrict (Ioo a (a + 1))
  let : IsProbabilityMeasure μa := window_probability a
  have hμ : μa.prod ν ≤ μStrip := by
    rw [scalarStripMeasure_eq_prod]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have hmem := hf.mono_measure hμ
  have hi : Integrable f (μa.prod ν) := hmem.integrable hp
  have hi' : Integrable (fun s ↦ ‖scalarStripModeSlice k f s‖) μa := by
    have hl := (locallyIntegrable_scalarStripModeSlice hp hf k).integrableOn_isCompact
      (isCompact_Icc (a := a) (b := a + 1))
    exact (hl.mono_set Ioo_subset_Icc_self).norm
  have hbound : ∀ᵐ s ∂μa, ‖scalarStripModeSlice k f s‖ ≤ ∫ t, ‖f (s, t)‖ ∂ν := by
    filter_upwards [hi.prod_right_ae] with s hs
    change ‖∫ t, scalarStripModeProbe k f (s, t) ∂ν‖ ≤ _
    exact norm_integral_le_of_norm_le hs.norm (ae_of_all _ fun t ↦ norm_modeProbe_le k f (s, t))
  calc
    _ ≤ ∫ s, (∫ t, ‖f (s, t)‖ ∂ν) ∂μa := integral_mono_ae hi' hi.norm.integral_prod_left hbound
    _ = ∫ z, ‖f z‖ ∂(μa.prod ν) := (integral_prod _ hi.norm).symm
    _ ≤ (eLpNorm f p (μa.prod ν)).toReal := by
      simpa only [measure_univ, ENNReal.one_rpow, ENNReal.toReal_one, one_mul] using
        hmem.integral_norm_le_mul_eLpNorm hp
    _ ≤ _ := ENNReal.toReal_mono hf.eLpNorm_ne_top (eLpNorm_mono_measure f hμ)

/-- A modal coefficient represented by an exponentially growing trajectory
on either tail must have zero amplitude in the literal Lᵖ strip target. -/
theorem scalarStripModeSlice_coeff_eq_zero_of_growth {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Point → ℂ} (hf : MemLp f p μStrip) (k : ℤ) {B : ℝ → ℝ} {c : ℝ}
    (h : scalarStripModeSlice k f =ᵐ[volume] fun s ↦ Real.exp (B s) * c)
    (hGrowth : Tendsto B atBot atTop ∨ Tendsto B atTop atTop) :
    c = 0 := by
  by_contra hc
  let M := (eLpNorm f p μStrip).toReal
  have hGrow {l : Filter ℝ} (hl : Tendsto B l atTop) :
      ∀ᶠ s in l, M + 1 ≤ ‖Real.exp (B s) * c‖ := by
    have ht := ((Real.tendsto_exp_atTop.comp hl).const_mul_atTop (abs_pos.mpr hc))
    refine (tendsto_atTop.1 ht (M + 1)).mono ?_
    intro s hs
    rwa [norm_mul, Real.norm_of_nonneg (Real.exp_pos _).le, Real.norm_eq_abs, mul_comm]
  obtain ⟨a, ha⟩ : ∃ a : ℝ, ∀ s ∈ Ioo a (a + 1),
      M + 1 ≤ ‖Real.exp (B s) * c‖ := by
    rcases hGrowth with hB | hB
    · obtain ⟨r, hr⟩ := eventually_atBot.1 (hGrow hB)
      refine ⟨r - 1, fun s hs ↦ ?_⟩
      exact hr s (by linarith [hs.2])
    · obtain ⟨r, hr⟩ := eventually_atTop.1 (hGrow hB)
      exact ⟨r, fun s hs ↦ hr s hs.1.le⟩
  let μa : Measure ℝ := volume.restrict (Ioo a (a + 1))
  let : IsProbabilityMeasure μa := window_probability a
  have hl := (locallyIntegrable_scalarStripModeSlice hp hf k).integrableOn_isCompact
    (isCompact_Icc (a := a) (b := a + 1))
  have hInt : Integrable (fun s ↦ ‖scalarStripModeSlice k f s‖) μa :=
    (hl.mono_set Ioo_subset_Icc_self).norm
  have hLower : M + 1 ≤ ∫ s, ‖scalarStripModeSlice k f s‖ ∂μa := by
    have hAE : ∀ᵐ s ∂μa, M + 1 ≤ ‖scalarStripModeSlice k f s‖ := by
      filter_upwards [ae_restrict_mem measurableSet_Ioo, ae_restrict_of_ae h] with s hs he
      rw [he]
      exact ha s hs
    simpa using integral_mono_ae (integrable_const (M + 1)) hInt hAE
  have hUpper := integral_norm_scalarStripModeSlice_unit_le hp hf k a
  change (∫ s, ‖scalarStripModeSlice k f s‖ ∂μa) ≤ M at hUpper
  linarith

end JainFirst.Native.StripAnalysis

