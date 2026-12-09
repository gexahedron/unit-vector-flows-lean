module

public import JainFirst.Native.BlockF2Sobolev
public import JainFirst.StripGluingMorrey
import all JainFirst.Native.BlockF2Sobolev
import all JainFirst.Native.BlockCEnergy
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import all TauCeti.Analysis.Sobolev.Strip.Jet

/-!
# Morrey control in the literal growing block norm

The integrated strip estimate applies to the actual V2 core, which is smooth
within the closed strip. Removing the growing weight is a contraction. Hence
the V2 raw norm controls values uniformly up to both sides, and smooth values
represented by one completed jet are unique on the entire closed strip.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

open NativeInterface.V2 StripGluing.Sobolev

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

private theorem norm_unweightRawL_le (δ : ℝ) (hδ : 0 ≤ δ)
    (v : Lp (CornerCoordinates × CornerCoordinates × CornerCoordinates) 4
      (volume.restrict Floer.openStrip)) : ‖unweightRawL δ hδ 4 v‖ ≤ ‖v‖ := by
  have h : ‖unweightRawL δ hδ 4 v‖ ≤ 1 * ‖v‖ := by
    apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [unweightRawL_ae δ hδ 4 v] with z hz
    rw [hz, norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right (unweight_bound hδ z.1) (norm_nonneg _)
  simpa only [one_mul] using h

/-- A common pointwise bound in the actual V2 growing raw norm, for every smooth
represented section, including sections without compact support. -/
theorem exists_strip_value_bound (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ (ξ : ℝ × ℝ → CornerCoordinates)
        (v : Lp (CornerCoordinates × CornerCoordinates × CornerCoordinates) 4
          (volume.restrict Floer.openStrip)),
        ContDiffOn ℝ 1 ξ Floer.closedStrip →
        (v : ℝ × ℝ → CornerCoordinates × CornerCoordinates × CornerCoordinates)
          =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ →
        ∀ z ∈ Floer.closedStrip, ‖ξ z‖ ≤ C * ‖v‖ := by
  obtain ⟨C, hC⟩ := exists_enorm_le_mul_eLpNorm_jet (V := CornerCoordinates)
    (p := (4 : ℝ≥0)) (by norm_num)
  refine ⟨C, C.coe_nonneg, fun ξ v hξ hv z hz ↦ ?_⟩
  have hξi : ContDiffOn ℝ 1 ξ ((univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1) :=
    hξ.mono (fun _ hw ↦ Ioo_subset_Icc_self hw.2)
  have hξc : ContinuousOn ξ ((univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1) :=
    hξ.continuousOn.mono (fun _ hw ↦ hw.2)
  have hz' : z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := ⟨mem_univ _, hz⟩
  have hb := hC hξi hξc z hz'
  have hw : unweightRawL δ hδ 4 v =ᵐ[volume.restrict Floer.openStrip]
      TauCeti.StripSobolev.jet ξ := by
    filter_upwards [unweightRawL_ae δ hδ 4 v, hv,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
      with w hw hvw hwin
    rw [hw, hvw, stripJet_unweight hwin]
  rw [TauCeti.StripSobolev.stripMeasure, ← restrict_openStrip_eq_closedStrip,
    ← eLpNorm_congr_ae hw] at hb
  have hb' : ‖ξ z‖ₑ ≤ (C : ℝ≥0∞) * ‖unweightRawL δ hδ 4 v‖ₑ := by
    convert hb using 1; norm_num [Lp.eNorm_def]
  have hr := ENNReal.toReal_mono (by finiteness) hb'
  have hr' : ‖ξ z‖ ≤ (C : ℝ) * ‖unweightRawL δ hδ 4 v‖ := by
    simpa only [toReal_eNorm, ENNReal.toReal_mul, ENNReal.coe_toReal] using hr
  exact hr'.trans (mul_le_mul_of_nonneg_left (norm_unweightRawL_le δ hδ v) C.coe_nonneg)

/-- A smooth section represented by a completed jet with zero raw norm is zero on
both sides as well as in the interior. -/
theorem strip_smooth_value_eq_zero {δ : ℝ} (hδ : 0 ≤ δ)
    {ξ : ℝ × ℝ → CornerCoordinates}
    (hξ : ContDiffOn ℝ 1 ξ Floer.closedStrip)
    (hreal : (0 : Lp (CornerCoordinates × CornerCoordinates × CornerCoordinates) 4
      (volume.restrict Floer.openStrip))
        =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ) :
    EqOn ξ 0 Floer.closedStrip := by
  obtain ⟨C, -, hC⟩ := exists_strip_value_bound δ hδ
  intro z hz
  have hb := hC ξ 0 hξ hreal z hz
  rw [norm_zero, mul_zero] at hb
  exact norm_le_zero_iff.mp hb

end JainFirst.Native.Slice.Block
