module

public import JainFirst.NativeInterface.PolygonCompactNormComparison
public import JainFirst.NativeInterface.PolygonDiscMorrey
import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! The actual polygon jet controls values uniformly on its compact
middle. Only the Euclidean cut of the field on a compact window uses
the closed-disc Morrey estimate. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.NativeInterface

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  {n : ℕ} {d : Domain n} {S : SobolevData}

theorem exists_enorm_le_polygonCompact_weightedJet (hS : S.Valid d)
    {K : Set ℂ} (hK : IsCompact K) (hKd : K ⊆ d.surface) {p : ℝ≥0} (hp : 2 < p) :
    ∃ C : ℝ≥0, ∀ {ξ : ℂ → V}, ContDiffOn ℝ 1 ξ d.surface → ∀ w ∈ K,
      ‖ξ w‖ₑ ≤ C * eLpNorm (weightedJet S d ξ) p S.measure := by
  obtain ⟨χ, hχ, hχ01, hχ1, hχc, hχs, _⟩ := exists_polygonWeightedWindow hS hK hKd p
  let J := tsupport χ ∩ Floer.closedDisc
  have hJ : IsCompact J := hχc.inter_right isClosed_closedBall
  have hJd : J ⊆ d.surface := fun _ hz ↦ ⟨hz.2, hχs hz.1⟩
  have hJm := hJ.isClosed.measurableSet
  obtain ⟨C, hC, hcmp⟩ := exists_polygonCompact_measureComparison hS hJ hJd
  obtain ⟨B, hB, hBounds⟩ := exists_polygonCompact_pointwiseJetComparison (V := V) hS hJ hJd
  obtain ⟨D, hD⟩ : ∃ D, ∀ z, ‖fderiv ℝ χ z‖ ≤ D :=
    (hχ.continuous_fderiv (by simp)).bounded_above_of_compact_support (hχc.fderiv (𝕜 := ℝ))
  have hD₀ := (norm_nonneg _).trans (hD 0)
  obtain ⟨A, hA⟩ := exists_enorm_le_disc_eLpNorm (V := V) hp
  let T := (D + 1) * B
  have hT : 0 ≤ T := mul_nonneg (by positivity) hB
  let q : ℝ≥0∞ := p
  let δ := C ^ (1 / q).toReal
  have hδ : δ ≠ ⊤ := ENNReal.rpow_ne_top_of_nonneg ENNReal.toReal_nonneg hC
  let R : ℝ≥0∞ := A * (2 * (ENNReal.ofReal T * δ))
  have hR : R ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.coe_ne_top (ENNReal.mul_ne_top (by norm_num)
      (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hδ))
  refine ⟨R.toNNReal, fun {ξ} hξ w hw ↦ ?_⟩
  rw [ENNReal.coe_toNNReal hR]
  let f (z : ℂ) := χ z • ξ z
  let μ := (volume : Measure ℂ).restrict Floer.openDisc
  have hχone : χ w = 1 := mem_singleton_iff.1
    (show w ∈ χ ⁻¹' {1} from interior_subset (hχ1 hw))
  have hfw : f w = ξ w := by simp [f, hχone]
  have hχξ : ContDiffOn ℝ 1 f d.surface := (hχ.of_le (by simp)).contDiffOn.smul hξ
  have hfo : ContDiffOn ℝ 1 f Floer.openDisc :=
    hχξ.mono (DiscBoundaryExpansion.openDisc_subset_surface d)
  have hzero {z : ℂ} (hz : z ∉ tsupport χ) : f =ᶠ[𝓝 z] 0 := by
    filter_upwards [notMem_tsupport_iff_eventuallyEq.1 hz] with y hy
    simp [f, hy]
  have hfc : ContinuousOn f Floer.closedDisc := by
    intro z hz
    by_cases hs : z ∈ d.surface
    · have hn : d.surface ∈ 𝓝[Floer.closedDisc] z :=
        inter_mem_nhdsWithin _ (d.isOpen_compl_punctures.mem_nhds hs.2)
      exact (hχξ.continuousOn z hs).mono_of_mem_nhdsWithin hn
    · have hnot : z ∉ tsupport χ := fun hχz ↦ hs ⟨hz, hχs hχz⟩
      exact (continuousAt_const.congr (hzero hnot).symm).continuousWithinAt
  have hχnorm (z : ℂ) : ‖χ z‖ ≤ 1 := by
    have h := hχ01 (mem_range_self z)
    show ‖χ z‖ ≤ 1
    rw [Real.norm_eq_abs, abs_of_nonneg h.1]
    exact h.2
  have h₁ (z : ℂ) (hz : z ∈ J) (hzo : z ∈ Floer.openDisc) :
      ‖f z‖ ≤ T * ‖weightedJet S d ξ z‖ := by
    have hb := (hBounds ξ hz hzo).1
    rw [norm_smul]
    calc
      ‖χ z‖ * ‖ξ z‖ ≤ 1 * (B * ‖weightedJet S d ξ z‖) := by
        gcongr
        exact hχnorm z
      _ ≤ T * ‖weightedJet S d ξ z‖ := by
        dsimp only [T]
        rw [one_mul, mul_assoc]
        exact le_mul_of_one_le_left (by positivity) (by linarith)
  have h₂ (z : ℂ) (hz : z ∈ J) (hzo : z ∈ Floer.openDisc) :
      ‖fderiv ℝ f z‖ ≤ T * ‖weightedJet S d ξ z‖ := by
    have hχd := (hχ.differentiable (by simp) z)
    have hξd := (hξ.mono (DiscBoundaryExpansion.openDisc_subset_surface d))
      |>.differentiableOn one_ne_zero |>.differentiableAt (isOpen_ball.mem_nhds hzo)
    have hb := hBounds ξ hz hzo
    rw [fderiv_fun_smul hχd hξd]
    calc
      _ ≤ ‖χ z‖ * ‖fderiv ℝ ξ z‖ + ‖fderiv ℝ χ z‖ * ‖ξ z‖ := by
        refine (norm_add_le _ _).trans ?_
        rw [norm_smul, ContinuousLinearMap.norm_smulRight_apply]
      _ ≤ 1 * (B * ‖weightedJet S d ξ z‖) + D * (B * ‖weightedJet S d ξ z‖) := by
        gcongr
        · exact hχnorm z
        · exact hb.2
        · exact hD z
        · exact hb.1
      _ = _ := by dsimp [T]; ring
  have hμo : ∀ᵐ z ∂μ, z ∈ Floer.openDisc := ae_restrict_mem isOpen_ball.measurableSet
  have hfold {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] (g : ℂ → F)
      (hg : AEStronglyMeasurable g μ)
      (hgzero : ∀ z ∈ Floer.openDisc, z ∉ J → g z = 0)
      (hpoint : ∀ z ∈ J, z ∈ Floer.openDisc → ‖g z‖ ≤ T * ‖weightedJet S d ξ z‖) :
      eLpNorm g q μ ≤ ENNReal.ofReal T * δ * eLpNorm (weightedJet S d ξ) q S.measure := by
    have hEq : J.indicator g =ᵐ[μ] g := by
      filter_upwards [hμo] with z hz
      by_cases h : z ∈ J
      · exact indicator_of_mem h _
      · rw [indicator_of_notMem h, hgzero z hz h]
    rw [← eLpNorm_congr_ae hEq, eLpNorm_indicator_eq_eLpNorm_restrict hJm.nullMeasurableSet]
    have hpnt : ∀ᵐ z ∂μ.restrict J, ‖g z‖ ≤ T * ‖weightedJet S d ξ z‖ := by
      filter_upwards [ae_restrict_mem hJm, ae_restrict_of_ae hμo] with z hz ho
      exact hpoint z hz ho
    have hc := eLpNorm_le_mul_eLpNorm_of_ae_le_mul hg.restrict hpnt q
    have hscl : eLpNorm (weightedJet S d ξ) q (C • S.measure.restrict J) ≤
        δ * eLpNorm (weightedJet S d ξ) q (S.measure.restrict J) := by
      simpa only [δ, smul_eq_mul] using eLpNorm_smul_measure_le C (weightedJet S d ξ) q
        (S.measure.restrict J)
    have hNorm := (eLpNorm_mono_measure (weightedJet S d ξ) hcmp).trans
      (hscl.trans (mul_le_mul_right (eLpNorm_mono_measure _ Measure.restrict_le_self) δ))
    exact hc.trans ((mul_le_mul_right hNorm _).trans_eq (mul_assoc _ _ _).symm)
  have hcut : eLpNorm f q μ ≤ ENNReal.ofReal T * δ * eLpNorm (weightedJet S d ξ) q S.measure :=
    hfold f (hfo.continuousOn.aestronglyMeasurable isOpen_ball.measurableSet)
      (fun z hz hn ↦ (hzero (fun hs ↦ hn ⟨hs, ball_subset_closedBall hz⟩)).self_of_nhds) h₁
  have hderiv : eLpNorm (fderiv ℝ f) q μ ≤
      ENNReal.ofReal T * δ * eLpNorm (weightedJet S d ξ) q S.measure :=
    hfold _ ((hfo.continuousOn_fderiv_of_isOpen isOpen_ball le_rfl).aestronglyMeasurable
      isOpen_ball.measurableSet)
      (fun z hz hn ↦ by
        rw [(hzero (fun hs ↦ hn ⟨hs, ball_subset_closedBall hz⟩)).fderiv_eq]
        simp [Pi.zero_def]) h₂
  rw [← hfw]
  calc
    _ ≤ A * (eLpNorm f q μ + eLpNorm (fderiv ℝ f) q μ) :=
      hA hfo hfc w (hKd hw).1
    _ ≤ R * eLpNorm (weightedJet S d ξ) q S.measure := by
      exact (mul_le_mul_right (add_le_add hcut hderiv) _).trans_eq (by dsimp [R]; ring)

end JainFirst.NativeInterface
