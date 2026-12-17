module

public import JainFirst.NativeInterface.PolygonSurfaceLp
public import JainFirst.Floer.PolygonCalculus
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! Compact windows in the actual weighted polygon equation have finite norm.
They carry the domain-dependent zeroth residual supported away from punctures. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.NativeInterface

variable {n : ℕ} {d : Domain n} {S : SobolevData}

/-- The cylindrical area can be infinite near punctures, but is finite on
every compact subset of the genuine punctured surface. -/
theorem polygonMeasure_lt_top_of_compact (hS : S.Valid d) {K : Set ℂ}
    (hK : IsCompact K) (hKd : K ⊆ d.surface) :
    S.measure K < ⊤ := by
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hS.2.2.2.1.continuousOn.mono hKd)
  have hDensity : ∀ᵐ z ∂(volume : Measure ℂ).restrict K, S.density z ≤ ENNReal.ofReal C := by
    filter_upwards [ae_restrict_mem hK.isClosed.measurableSet] with z hz
    have hzfin := (hS.2.2.2.2.2 z (hKd hz)).2.2.1.ne
    rw [← ENNReal.ofReal_toReal hzfin]
    apply ENNReal.ofReal_le_ofReal
    exact (le_abs_self _).trans (by simpa only [Real.norm_eq_abs] using hC _ hz)
  calc
    S.measure K ≤ ((volume : Measure ℂ).withDensity S.density) K :=
      Measure.restrict_le_self _
    _ = ∫⁻ z in K, S.density z ∂volume := withDensity_apply _ hK.isClosed.measurableSet
    _ ≤ ∫⁻ _ in K, ENNReal.ofReal C ∂(volume : Measure ℂ) := lintegral_mono_ae hDensity
    _ < ⊤ := by
      rw [setLIntegral_const]
      exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top hK.measure_lt_top

/-- A genuine smooth cut-off away from the punctures determines an integrable
window after multiplication by the original growing weight. -/
theorem memLp_polygonWeightedWindow (hS : S.Valid d) (χ : ℂ → ℝ)
    (hχ : Continuous χ) (hχc : HasCompactSupport χ)
    (hχs : tsupport χ ⊆ (range d.puncture)ᶜ) (p : ℝ≥0∞) :
    MemLp (fun z ↦ S.weight z * χ z) p S.measure := by
  let K := tsupport χ ∩ Floer.closedDisc
  let f (z : ℂ) := S.weight z * χ z
  have hK : IsCompact K := hχc.inter_right isClosed_closedBall
  have hKd : K ⊆ d.surface := fun _ hz ↦ ⟨hz.2, hχs hz.1⟩
  have hKm := hK.isClosed.measurableSet
  have hc : ContinuousOn f d.surface := hS.2.2.1.continuousOn.mul hχ.continuousOn
  have hMeas : AEStronglyMeasurable f S.measure :=
    (hc.mono (DiscBoundaryExpansion.openDisc_subset_surface d)).aestronglyMeasurable isOpen_ball.measurableSet
  have : IsFiniteMeasure (S.measure.restrict K) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact polygonMeasure_lt_top_of_compact hS hK hKd⟩
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hc.mono hKd)
  have hKlp : MemLp f p (S.measure.restrict K) := MemLp.of_bound hMeas.restrict C (by
    filter_upwards [ae_restrict_mem hKm] with z hz using hC z hz)
  apply ((memLp_indicator_iff_restrict hKm.nullMeasurableSet).2 hKlp).ae_eq
  have hOpen : ∀ᵐ z ∂S.measure, z ∈ Floer.openDisc := ae_restrict_mem isOpen_ball.measurableSet
  filter_upwards [hOpen] with z hz
  by_cases h : z ∈ K
  · exact indicator_of_mem h _
  · have hno : z ∉ tsupport χ := fun hc ↦ h ⟨hc, ball_subset_closedBall hz⟩
    rw [indicator_of_notMem h, image_eq_zero_of_notMem_tsupport hno, mul_zero]

/-- Compact core of a transported reference residual admits a smooth weighted
window equal to its original weight near that core. -/
theorem exists_polygonWeightedWindow (hS : S.Valid d) {K : Set ℂ}
    (hK : IsCompact K) (hKd : K ⊆ d.surface) (p : ℝ≥0∞) :
    ∃ χ : ℂ → ℝ, ContDiff ℝ ∞ χ ∧ range χ ⊆ Icc 0 1 ∧
      K ⊆ interior (χ ⁻¹' {1}) ∧ HasCompactSupport χ ∧
      tsupport χ ⊆ (range d.puncture)ᶜ ∧
      MemLp (fun z ↦ S.weight z * χ z) p S.measure := by
  obtain ⟨χ, hχ, hχ01, hχ1, hχc, hχs⟩ := hK.exists_contDiff_cutoff
    d.isOpen_compl_punctures (fun z hz ↦ (hKd hz).2)
  exact ⟨χ, hχ, hχ01, hχ1, hχc, hχs, memLp_polygonWeightedWindow hS χ hχ.continuous hχc hχs p⟩

end JainFirst.NativeInterface
