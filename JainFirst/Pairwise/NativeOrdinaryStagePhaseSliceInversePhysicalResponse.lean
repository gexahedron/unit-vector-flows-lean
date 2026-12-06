module

public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseProbe
public import JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlicesAllStages
public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseIntegratedResponse

/-! The exact diagonal response of the ordinary physical tests on the
two original directional modes, and exact zero of the crossed terms.
The true component alignment includes the moving corner twist. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open Floer Floer.V4 NativeInterface.V2 Native.StripAnalysis JainFirst.Native.Slice.Block
open TrineAmbient.PhysicalPhaseSlices NativeOrdinaryPhysicalPhaseSlices
open JainFirst.StripGluing
open NativeOrdinaryTwistedSpliceSource
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.StageGluing.Frames Unconditional.StageGluing.RightInverse
open Unconditional.StageGluing.Frames.NeckContinuity (NeckRay)
open Unconditional.StageGluing.RightInverse.Retained
open Unconditional.StageGluing.RightInverse.Retained.Comparison

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

def ordinaryPhaseDensity {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : InteriorPhaseTest E) (f : Point → E) (z : Point) : ℝ :=
  K.cutoff z * K.covector (f z)

/-- The absolute mass of the real compact calibrated physical phase. -/
def ordinaryPhaseMass {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : InteriorPhaseTest E) (f : Point → E) : ℝ :=
  ∫ w, |ordinaryPhaseDensity K f w| ∂ν

theorem ordinaryPhaseMass_nonneg {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : InteriorPhaseTest E) (f : Point → E) : 0 ≤ ordinaryPhaseMass K f :=
  integral_nonneg (fun _ ↦ abs_nonneg _)

private theorem abs_ordinaryMoment_sub_one_le
    {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (K : InteriorPhaseTest E) (f : Point → E)
    (hf : ContDiffOn ℝ ∞ f Floer.openStrip)
    (hOne : (∫ w,ordinaryPhaseDensity K f w) = 1)
    {g : Point → ℝ} (hg : Continuous g) {ε : ℝ}
    (hε : ∀ w ∈ tsupport K.cutoff, |g w - 1| ≤ ε) :
    |(∫ w,ordinaryPhaseDensity K f w * g w ∂ν) - 1| ≤
      ε * ∫ w,|ordinaryPhaseDensity K f w| ∂ν := by
  let d := ordinaryPhaseDensity K f
  have hd : Continuous d := by
    have hg' := K.covector.contDiff.comp_contDiffOn hf
    exact (hg'.contDiff_smul_of_tsupport_subset (isOpen_Ioo.preimage continuous_snd)
      K.smooth.contDiffOn K.interior).continuous
  have hc : HasCompactSupport d := K.compact.mul_right
  have hdi : Integrable d ν := hd.integrable_of_hasCompactSupport hc
  have hgi : Integrable (fun w ↦ d w * g w) ν :=
    (hd.mul hg).integrable_of_hasCompactSupport hc.mul_right
  have hdiff : Integrable (fun w ↦ d w * (g w - 1)) ν :=
    (hd.mul (hg.sub continuous_const)).integrable_of_hasCompactSupport hc.mul_right
  have hEq : (fun w ↦ d w * g w - d w) = (fun w ↦ d w * (g w - 1)) := by
    funext w
    ring
  have hNorm : (∫ w,d w ∂ν) = 1 := by
    refine (setIntegral_eq_integral_of_forall_compl_eq_zero (s := Floer.openStrip)
      (fun w hw ↦ ?_)).trans hOne
    have hz : K.cutoff w = 0 := image_eq_zero_of_notMem_tsupport (fun hw' ↦ hw (K.interior hw'))
    simp [d,ordinaryPhaseDensity,hz]
  change |(∫ w,d w * g w ∂ν) - 1| ≤ ε * ∫ w,|d w| ∂ν
  rw [← hNorm,← integral_sub hgi hdi,hEq,← integral_const_mul]
  calc
    |∫ w,d w * (g w - 1) ∂ν| ≤ ∫ w,|d w * (g w - 1)| ∂ν := by
      simpa only [Real.norm_eq_abs] using
        (norm_integral_le_integral_norm (μ := ν) (fun w ↦ d w * (g w - 1)))
    _ ≤ ∫ w,ε * |d w| ∂ν := by
      apply integral_mono_ae hdiff.abs (hdi.abs.const_mul ε)
      filter_upwards with w
      by_cases hw : w ∈ tsupport K.cutoff
      · rw [abs_mul,mul_comm ε]
        exact mul_le_mul_of_nonneg_left (hε w hw) (abs_nonneg _)
      · have hz : d w = 0 := by simp [d,ordinaryPhaseDensity,image_eq_zero_of_notMem_tsupport hw]
        simp [hz]

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}
  {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
  {hw : StageWeight G φ P δ} {s : Finset E}
  {input middle output : mixedStageChord G (P.data s) s}
  {u : Strip (P.data s) middle output} {v : Strip (P.data s) input middle}
  (W : RetainedFrames G φ hw u v) (Mo : ExteriorModels W)
  (C : OriginalPairPhysicalPhaseSlices W)

local notation "Fibre" => Dart E → EuclideanSpace ℝ (Fin 2)
local notation "T" R:max => W.frames.transport (R : ℝ) (Subtype.property R)
local notation "D" R:max => W.restored (R : ℝ) (Subtype.property R)
def phaseInverseTwist (R : NeckRay W) : Fibre ≃L[ℝ] Fibre :=
  (cornerTwist (T R)).symm.toContinuousLinearEquiv

/-- On the exact original splice planes, both scaled covectors use the
same real physical map as their counterparts in the native chart. -/
def scaledOrdinaryPhaseOnRestored (R : NeckRay W) :
    StripW1p δ (restoredPlanes (D R)) 4 →L[ℝ] (ℝ × ℝ) :=
  (Real.exp (δ * R.val) • C.left.sourceFunctional hw.1.le R.val (phaseInverseTwist W R)).prod
    (Real.exp (δ * R.val) • C.right.sourceFunctional hw.1.le (-R.val) (phaseInverseTwist W R))

private theorem left_inverse_alignment_read (R : NeckRay W) (w : Fibre) :
    (phaseInverseTwist W R) (((shiftedOn_left W Mo R.val R.property).align (-1)).symm w) =
      (leftComponentCoordinate W).symm w := by
  have h := align_cornerTwist_left W Mo R ((leftComponentCoordinate W).symm w)
  rw [(leftComponentCoordinate W).apply_symm_apply] at h
  have hh := congrArg (fun z ↦ ((shiftedOn_left W Mo R.val R.property).align (-1)).symm z) h
  rw [ContinuousLinearEquiv.symm_apply_apply] at hh
  rw [← hh]
  exact (cornerTwist (T R)).symm_apply_apply _

private theorem right_inverse_alignment_read (R : NeckRay W) (w : Fibre) :
    (phaseInverseTwist W R) (((shiftedOn_right W Mo R.val R.property).align 1).symm w) =
      (rightComponentCoordinate W).symm w := by
  have h := align_cornerTwist_right W Mo R ((rightComponentCoordinate W).symm w)
  rw [(rightComponentCoordinate W).apply_symm_apply] at h
  have hh := congrArg (fun z ↦ ((shiftedOn_right W Mo R.val R.property).align 1).symm z) h
  rw [ContinuousLinearEquiv.symm_apply_apply] at hh
  rw [← hh]
  exact (cornerTwist (T R)).symm_apply_apply _

private theorem abs_longitudinal_of_componentWindow {B : ℝ} {z : Point}
    (h : z ∈ componentPhaseWindow B) : |z.1| ≤ B :=
  abs_le.mpr ⟨h.1.1.le,h.1.2.le⟩

/-- Quantitative diagonal and zero-cross tests of the exact left
physical column. Its true raw derivative mode is fixed before neck. -/
theorem left_physical_patched_response
    (R : NeckRay W) (hR : 0 < R.val) (hWindow : 2 * C.width ≤ R.val)
    (b : StripFibreMap (shiftedStripPlanes Mo.left.planes R.val) (restoredPlanes (D R)))
    (hB : ∀ z, b.toFun z = threeStripSourceWeight R.val 0 z.1 •
      (((shiftedOn_left W Mo R.val R.property).align (-1)).symm).toContinuousLinearMap)
    (q : StripW1p 0 Mo.left.planes 4)
    (hQ : (fun z : Point ↦ (q.val z).1) =ᵐ[ν] fun z ↦ Real.exp (-δ * z.1) •
      mixedStageCompatibleCoreTranslationField G φ W.axes u Mo.left.frame z) :
    let x := stripWeightGauge 0 δ (restoredPlanes (D R)) 4 (nativeFibrePatch 4 R.val b q)
    |(scaledOrdinaryPhaseOnRestored W C R x).1 - 1| ≤
      (δ / R.val) * ordinaryPhaseMass C.left (leftPhysicalTranslation W) ∧
      (scaledOrdinaryPhaseOnRestored W C R x).2 = 0 := by
  dsimp only
  constructor
  · have hRead := scaled_phase_of_ordinaryPatched_mode q
      (mixedStageCompatibleCoreTranslationField G φ W.axes u Mo.left.frame) (-δ) hQ
      hw.1.le C.left R.val (phaseInverseTwist W R) b (leftPhysicalTranslation W) (by
        intro z hz
        have hW := abs_longitudinal_of_componentWindow (C.left_support hz)
        change |z.1 + R.val| ≤ C.width at hW
        rw [hB,(sourceCutoffs_left_window hR hWindow hW).1,one_smul]
        exact (left_inverse_alignment_read W Mo R _).trans (by rw [leftPhysicalTranslation,Mo.left_frame]))
    rw [abs_of_pos hR] at hRead
    simp only [scaledOrdinaryPhaseOnRestored,ContinuousLinearMap.prod_apply,
      smul_apply,smul_eq_mul,hRead]
    apply abs_ordinaryMoment_sub_one_le C.left (leftPhysicalTranslation W)
    · exact (leftComponentCoordinate W).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        ((contDiffOn_mixedStageCompatibleCoreTranslationField G φ W.axes u W.left).mono
          (fun _ hw' ↦ Ioo_subset_Icc_self hw'))
    · exact C.left_normalized
    · fun_prop
    · exact fun z hz ↦ left_diagonal_phase_factor_bound δ hw.1.le hR hWindow
        (abs_longitudinal_of_componentWindow (C.left_support hz))
  · have hZero := crossed_phase_of_ordinaryPatched_mode_zero q
      (mixedStageCompatibleCoreTranslationField G φ W.axes u Mo.left.frame) (-δ) hQ
      hw.1.le C.right R.val (-R.val) (phaseInverseTwist W R) b (by
        intro z hz
        have hW := abs_longitudinal_of_componentWindow (C.right_support hz)
        change |z.1 + -R.val| ≤ C.width at hW
        rw [← sub_eq_add_neg] at hW
        rw [hB,(sourceCutoffs_right_window hR hWindow hW).2]
        exact zero_smul ℝ _)
    simp only [scaledOrdinaryPhaseOnRestored,ContinuousLinearMap.prod_apply,
      smul_apply,hZero,smul_zero]

/-- Quantitative diagonal and zero-cross tests of the right column
through the actual output-to-middle-normalized physical coordinates. -/
theorem right_physical_patched_response
    (R : NeckRay W) (hR : 0 < R.val) (hWindow : 2 * C.width ≤ R.val)
    (b : StripFibreMap (shiftedStripPlanes Mo.right.planes (-R.val)) (restoredPlanes (D R)))
    (hB : ∀ z, b.toFun z = threeStripSourceWeight R.val 2 z.1 •
      (((shiftedOn_right W Mo R.val R.property).align 1).symm).toContinuousLinearMap)
    (q : StripW1p 0 Mo.right.planes 4)
    (hQ : (fun z : Point ↦ (q.val z).1) =ᵐ[ν] fun z ↦ Real.exp (δ * z.1) •
      mixedStageCompatibleCoreTranslationField G φ W.axes v Mo.right.frame z) :
    let x := stripWeightGauge 0 δ (restoredPlanes (D R)) 4 (nativeFibrePatch 4 (-R.val) b q)
    |(scaledOrdinaryPhaseOnRestored W C R x).2 - 1| ≤
      (δ / R.val) * ordinaryPhaseMass C.right (rightPhysicalTranslation W) ∧
      (scaledOrdinaryPhaseOnRestored W C R x).1 = 0 := by
  dsimp only
  constructor
  · have hRead := scaled_phase_of_ordinaryPatched_mode q
      (mixedStageCompatibleCoreTranslationField G φ W.axes v Mo.right.frame) δ hQ
      hw.1.le C.right (-R.val) (phaseInverseTwist W R) b (rightPhysicalTranslation W) (by
        intro z hz
        have hW := abs_longitudinal_of_componentWindow (C.right_support hz)
        change |z.1 + -R.val| ≤ C.width at hW
        rw [← sub_eq_add_neg] at hW
        rw [hB,(sourceCutoffs_right_window hR hWindow hW).1,one_smul]
        exact (right_inverse_alignment_read W Mo R _).trans (by rw [rightPhysicalTranslation,Mo.right_frame]))
    rw [abs_neg,abs_of_pos hR] at hRead
    simp only [scaledOrdinaryPhaseOnRestored,ContinuousLinearMap.prod_apply,
      smul_apply,smul_eq_mul,hRead,sub_neg_eq_add]
    apply abs_ordinaryMoment_sub_one_le C.right (rightPhysicalTranslation W)
    · exact (rightComponentCoordinate W).symm.toContinuousLinearEquiv.contDiff.comp_contDiffOn
        ((contDiffOn_mixedStageCompatibleCoreTranslationField G φ W.axes v W.right).mono
          (fun _ hw' ↦ Ioo_subset_Icc_self hw'))
    · exact C.right_normalized
    · fun_prop
    · exact fun z hz ↦ right_diagonal_phase_factor_bound δ hw.1.le hR hWindow
        (abs_longitudinal_of_componentWindow (C.right_support hz))
  · have hZero := crossed_phase_of_ordinaryPatched_mode_zero q
      (mixedStageCompatibleCoreTranslationField G φ W.axes v Mo.right.frame) δ hQ
      hw.1.le C.left (-R.val) R.val (phaseInverseTwist W R) b (by
        intro z hz
        have hW := abs_longitudinal_of_componentWindow (C.left_support hz)
        change |z.1 + R.val| ≤ C.width at hW
        rw [hB,(sourceCutoffs_left_window hR hWindow hW).2]
        exact zero_smul ℝ _)
    simp only [scaledOrdinaryPhaseOnRestored,ContinuousLinearMap.prod_apply,
      smul_apply,hZero,smul_zero]

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.right_physical_patched_response' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.right_physical_patched_response
