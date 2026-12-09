module

public import JainFirst.Native.StripAnalysis.StripRealFourierUniqueness
public import JainFirst.NativeInterface.V2.Strips
import all JainFirst.Native.StripAnalysis.StripRealFourierUniqueness
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Function.LpSeminorm.Prod
import Mathlib.MeasureTheory.Function.LpSpace.Indicator

/-! Fubini and real modal readout on the actual native strip measure. -/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set
open scoped ENNReal Topology

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "Width" => Ioo (0 : ℝ) 1
local notation "ν" => (volume.restrict Width : Measure ℝ)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure Point)

local instance : IsProbabilityMeasure ν := ⟨by simp⟩

theorem scalarStripMeasure_eq_prod : μStrip = (volume : Measure ℝ).prod ν := by
  have h : Floer.openStrip = (univ : Set ℝ) ×ˢ Width := by ext z; simp [Floer.openStrip]
  rw [h, Measure.volume_eq_prod ℝ ℝ, ← Measure.prod_restrict, Measure.restrict_univ]

/-- The real pairing with a transverse mode in one strip slice. -/
def scalarStripModeSlice (k : ℤ) (f : Point → ℂ) (s : ℝ) : ℝ :=
  scalarStripModePair k (fun t ↦ f (s, t))

/-- The real integrand of a transverse mode. -/
@[expose] def scalarStripModeProbe (k : ℤ) (f : Point → ℂ) (z : Point) : ℝ :=
  (Complex.exp (((Real.pi * (k : ℝ) * z.2 : ℝ) : ℂ) * I) * f z).re

private theorem continuous_modeProbeMultiplier (k : ℤ) :
    Continuous (fun z : Point ↦ Complex.exp (((Real.pi * (k : ℝ) * z.2 : ℝ) : ℂ) * I)) := by
  fun_prop

private theorem norm_modeProbe_le (k : ℤ) (f : Point → ℂ) (z : Point) :
    ‖scalarStripModeProbe k f z‖ ≤ ‖f z‖ := by
  rw [scalarStripModeProbe, Real.norm_eq_abs]
  exact (Complex.abs_re_le_norm _).trans_eq (by rw [norm_mul, Complex.norm_exp_ofReal_mul_I, one_mul])

private theorem memLp_modeProbe {p : ℝ≥0∞} {μ : Measure Point} {f : Point → ℂ}
    (hf : MemLp f p μ) (k : ℤ) : MemLp (scalarStripModeProbe k f) p μ := by
  refine hf.of_le (((continuous_modeProbeMultiplier k).aestronglyMeasurable.mul
    hf.aestronglyMeasurable).re) ?_
  exact ae_of_all _ (norm_modeProbe_le k f)

private theorem integrable_restrict_strip_rectangle {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Point → ℂ} (hf : MemLp f p μStrip) (a b : ℝ) :
    Integrable f ((volume.restrict (Icc a b)).prod ν) := by
  have hμ : (volume.restrict (Icc a b)).prod ν ≤ μStrip := by
    rw [scalarStripMeasure_eq_prod]
    exact Measure.prod_mono Measure.restrict_le_self le_rfl
  have : IsFiniteMeasure (volume.restrict (Icc a b)) :=
    isFiniteMeasure_restrict.2 (isCompact_Icc.measure_lt_top.ne)
  exact (hf.mono_measure hμ).integrable hp

/-- Every finite-exponent strip field has almost everywhere integrable transverse slices. -/
theorem ae_integrable_scalarStripSlice {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Point → ℂ} (hf : MemLp f p μStrip) :
    ∀ᵐ s ∂(volume : Measure ℝ), Integrable (fun t ↦ f (s, t)) ν := by
  have h (n : ℕ) : ∀ᵐ s ∂(volume : Measure ℝ), s ∈ Icc (-(n : ℝ)) n →
      Integrable (fun t ↦ f (s, t)) ν :=
    (ae_restrict_iff' measurableSet_Icc).1
      (integrable_restrict_strip_rectangle hp hf (-(n : ℝ)) n).prod_right_ae
  filter_upwards [ae_all_iff.2 h] with s hs
  obtain ⟨n : ℕ, hn⟩ := exists_nat_ge |s|
  exact hs n (abs_le.mp hn)

theorem locallyIntegrable_scalarStripModeSlice {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Point → ℂ} (hf : MemLp f p μStrip) (k : ℤ) :
    LocallyIntegrable (scalarStripModeSlice k f) := by
  refine locallyIntegrable_iff.2 fun K hK ↦ ?_
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : ℝ)
  have hsubset : K ⊆ Icc (-R) R := fun s hs ↦ by
    have hm := hR hs
    rw [mem_closedBall, dist_zero_right, Real.norm_eq_abs] at hm
    exact abs_le.mp hm
  have hInt := integrable_restrict_strip_rectangle hp hf (-R) R
  have hProbe : Integrable (scalarStripModeProbe k f) ((volume.restrict (Icc (-R) R)).prod ν) := by
    refine hInt.norm.mono' (((continuous_modeProbeMultiplier k).aestronglyMeasurable.mul
      hInt.aestronglyMeasurable).re) ?_
    exact ae_of_all _ (norm_modeProbe_le k f)
  have hSlice : IntegrableOn (scalarStripModeSlice k f) (Icc (-R) R) :=
    hProbe.integral_prod_left
  exact hSlice.mono_set hsubset

/-- The native strip pairing with a separated test is the pairing with its real mode coefficient. -/
theorem integral_mul_scalarStripModeSlice {p q : ℝ≥0∞} [q.HolderConjugate p]
    {f : Point → ℂ} (hf : MemLp f p μStrip) (k : ℤ) (ψ : ℝ → ℝ) (hψ : Continuous ψ)
    (hψc : HasCompactSupport ψ) :
    (∫ z, ψ z.1 * scalarStripModeProbe k f z ∂μStrip) =
      ∫ s, ψ s * scalarStripModeSlice k f s := by
  have hp : MemLp (fun z : Point ↦ ψ z.1) q μStrip := by
    rw [scalarStripMeasure_eq_prod]
    exact (hψ.memLp_of_hasCompactSupport (p := q) (μ := volume) hψc).comp_measurePreserving measurePreserving_fst
  have hInt : Integrable (fun z : Point ↦ ψ z.1 * scalarStripModeProbe k f z) μStrip :=
    hp.integrable_mul (memLp_modeProbe hf k)
  rw [scalarStripMeasure_eq_prod] at hInt ⊢
  rw [integral_prod _ hInt]
  apply integral_congr_ae
  apply ae_of_all
  intro s
  change (∫ t, ψ s * scalarStripModeProbe k f (s, t) ∂ν) = ψ s * scalarStripModeSlice k f s
  rw [integral_const_mul]
  rfl

/-- Vanishing of the countable real coefficients determines the original strip field. -/
theorem ae_eq_zero_of_scalarStripModeSlice_eq_zero {p : ℝ≥0∞} (hp : 1 ≤ p)
    {f : Point → ℂ} (hf : MemLp f p μStrip)
    (h : ∀ k : ℤ, scalarStripModeSlice k f =ᵐ[(volume : Measure ℝ)] 0) : f =ᵐ[μStrip] 0 := by
  have hs : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ t ∂ν, f (s, t) = 0 := by
    filter_upwards [ae_integrable_scalarStripSlice hp hf, ae_all_iff.2 h] with s hfs hks
    exact ae_eq_zero_of_scalarStripModePair_eq_zero hfs hks
  rw [scalarStripMeasure_eq_prod] at hf ⊢
  let g := hf.aestronglyMeasurable.mk f
  have hfg : f =ᵐ[(volume : Measure ℝ).prod ν] g := hf.aestronglyMeasurable.ae_eq_mk
  have hs' : ∀ᵐ s ∂(volume : Measure ℝ), ∀ᵐ t ∂ν, g (s, t) = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod hfg, hs] with s hfsg hfs
    filter_upwards [hfsg, hfs] with t ht ht'
    exact ht.symm.trans ht'
  have hm : MeasurableSet {z : Point | g z = 0} :=
    hf.aestronglyMeasurable.stronglyMeasurable_mk.measurableSet_eq_fun stronglyMeasurable_const
  exact hfg.trans ((Measure.ae_prod_mem_iff_ae_ae_mem hm).2 hs')

end JainFirst.Native.StripAnalysis

