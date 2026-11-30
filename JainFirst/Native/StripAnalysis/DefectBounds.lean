module

public import JainFirst.Native.StripAnalysis.FibreDefect
import all JainFirst.Native.StripAnalysis.FibreDefect
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Quantitative defect bounds for localized end frames

A bounded fibre change with exponentially small derivative gives an
exponentially small zeroth-order defect when the original zeroth-order
coefficients decay. This applies to longitudinal cutoffs that are constant
near infinity.
-/

public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff ENNReal

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripOpen_ae)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)
local notation "μStrip" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

/-- The operator norm of the explicit frame correction is controlled by the four
ordinary CLM products in its formula. -/
theorem norm_stripFibreCRCorrection_le (A J' S S' : Point → Endomorphism) (z : Point) :
    ‖stripFibreCRCorrection A J' S S' z‖ ≤
      ‖S' z‖ * ‖A z‖ + ‖A z‖ * ‖S z‖ + ‖fderiv ℝ A z‖ +
        ‖J' z‖ * ‖fderiv ℝ A z‖ := by
  unfold stripFibreCRCorrection
  have h1 : ‖fderiv ℝ A z (1, 0)‖ ≤ ‖fderiv ℝ A z‖ := by
    simpa using (fderiv ℝ A z).le_opNorm (1, 0)
  have h2 : ‖fderiv ℝ A z (0, 1)‖ ≤ ‖fderiv ℝ A z‖ := by
    simpa using (fderiv ℝ A z).le_opNorm (0, 1)
  exact (norm_add_le _ _).trans (add_le_add
    ((norm_add_le _ _).trans (add_le_add
      ((norm_sub_le _ _).trans (add_le_add
        (ContinuousLinearMap.opNorm_comp_le _ _)
        (ContinuousLinearMap.opNorm_comp_le _ _))) h1))
    ((ContinuousLinearMap.opNorm_comp_le _ _).trans
      (mul_le_mul_of_nonneg_left h2 (norm_nonneg (J' z)))))

/-- Exponential first-jet and zeroth-order bounds supply the exact bounded symbol
and compact-defect decay needed at a localized strip end. -/
theorem memLp_and_expDecay_stripFibreCRCorrection_of_endBounds
    (A J' S S' : Point → Endomorphism)
    (hA : ContDiffOn ℝ 1 A Floer.openStrip)
    (hJ' : ContinuousOn J' Floer.openStrip)
    (hS : ContinuousOn S Floer.openStrip) (hS' : ContinuousOn S' Floer.openStrip)
    {B L C κ : ℝ} (hB : 0 ≤ B) (hL : 0 ≤ L) (hC : 0 ≤ C) (hκ : 0 < κ)
    (hbounded : ∀ᵐ z ∂μStrip, ‖A z‖ ≤ B ∧ ‖J' z‖ ≤ L)
    (htail : ∀ᵐ z ∂μStrip, ‖S z‖ + ‖S' z‖ + ‖fderiv ℝ A z‖ ≤ C * Real.exp (-κ * |z.1|)) :
    MemLp (stripFibreCRCorrection A J' S S') ∞ μStrip ∧
      ∀ᵐ z ∂μStrip, ‖stripFibreCRCorrection A J' S S' z‖ ≤
        (B + 1 + L) * C * Real.exp (-κ * |z.1|) := by
  have ho : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hd := hA.continuousOn_fderiv_of_isOpen ho le_rfl
  have hd₁ : ContinuousOn (fun z ↦ fderiv ℝ A z (1, 0)) Floer.openStrip :=
    hd.clm_apply continuousOn_const
  have hd₂ : ContinuousOn (fun z ↦ fderiv ℝ A z (0, 1)) Floer.openStrip :=
    hd.clm_apply continuousOn_const
  have hcont : ContinuousOn (stripFibreCRCorrection A J' S S') Floer.openStrip :=
    (((hS'.clm_comp hA.continuousOn).sub (hA.continuousOn.clm_comp hS)).add hd₁).add
      (hJ'.clm_comp hd₂)
  have hM : 0 ≤ B + 1 + L := by positivity
  have he : ∀ᵐ z ∂μStrip, ‖stripFibreCRCorrection A J' S S' z‖ ≤
        (B + 1 + L) * C * Real.exp (-κ * |z.1|) := by
    filter_upwards [hbounded, htail] with z hz ht
    refine (norm_stripFibreCRCorrection_le A J' S S' z).trans ?_
    have h₁ := mul_le_mul_of_nonneg_left hz.1 (norm_nonneg (S' z))
    have h₂ := mul_le_mul_of_nonneg_right hz.1 (norm_nonneg (S z))
    have h₃ := mul_le_mul_of_nonneg_right hz.2 (norm_nonneg (fderiv ℝ A z))
    have h₄ := mul_le_mul_of_nonneg_left ht hM
    nlinarith [norm_nonneg (S z), norm_nonneg (S' z), norm_nonneg (fderiv ℝ A z),
      mul_nonneg hB (norm_nonneg (fderiv ℝ A z)),
      mul_nonneg hL (norm_nonneg (S z)), mul_nonneg hL (norm_nonneg (S' z))]
  refine ⟨memLp_top_of_bound (hcont.aestronglyMeasurable ho.measurableSet)
    ((B + 1 + L) * C) ?_, he⟩
  filter_upwards [he] with z hz
  exact hz.trans (mul_le_of_le_one_right (mul_nonneg hM hC)
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr hκ.le) (abs_nonneg _))))

end JainFirst.Native.StripAnalysis
