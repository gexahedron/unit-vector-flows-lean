module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopAttachmentBeads
import Mathlib.Geometry.Manifold.Algebra.LieGroup
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopAttachmentClock
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollision
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumRays

/-! A collared attachment equation and its actual marked maps for every positive edge length. -/

public noncomputable section

open Bundle Filter Function Set TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryOperationSelection TopUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "𝕋" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕀
local notation "𝕌" => ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) 𝕀
local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)

/-- The middle orbit is rescaled to the chosen length. The two exterior time
collars keep the original field, with its original time parametrization. -/
def topAttachmentFieldAtLength (L t : ℝ) (q : TrineLevel) : TangentSpace 𝕀 q :=
  (1 - window (t / L)) • trineAdaptiveField q +
    (deriv attachmentClock (t / L) / L) • topAttachmentAuxField q

theorem topAttachmentFieldAtLength_one (t : ℝ) (q : TrineLevel) :
    topAttachmentFieldAtLength 1 t q = topAttachmentField t q := by
  simp [topAttachmentFieldAtLength, topAttachmentField]

/-- Smoothness jointly in the edge length, its running time and the point
of the trine, on the entire positive-length parameter space. -/
theorem topAttachmentFieldAtLength_smooth :
    ContMDiffOn 𝕌 (ModelWithCorners.tangent 𝕀) ∞ (fun a : (ℝ × ℝ) × TrineLevel ↦
      (⟨a.2, topAttachmentFieldAtLength a.1.1 a.1.2 a.2⟩ : TangentBundle 𝕀 TrineLevel))
      {a | 0 < a.1.1} := by
  have hL : ContMDiff 𝕌 𝓘(ℝ, ℝ) ∞ (fun a : (ℝ × ℝ) × TrineLevel ↦ a.1.1) :=
    contMDiff_fst.comp contMDiff_fst
  have ht : ContMDiff 𝕌 𝓘(ℝ, ℝ) ∞ (fun a : (ℝ × ℝ) × TrineLevel ↦ a.1.2) :=
    contMDiff_snd.comp contMDiff_fst
  have hz (a : (ℝ × ℝ) × TrineLevel) (ha : a ∈ {a | 0 < a.1.1}) : a.1.1 ≠ 0 := ne_of_gt ha
  have hr := ht.contMDiffOn.div₀ hL.contMDiffOn hz
  have hd : ContDiff ℝ ∞ (deriv attachmentClock) :=
    (show ContDiff ℝ (∞ + 1) attachmentClock by simpa using attachmentClock_smooth).deriv'
  have hc : ContMDiffOn 𝕌 𝓘(ℝ, ℝ) ∞ (fun a : (ℝ × ℝ) × TrineLevel ↦
      1 - window (a.1.2 / a.1.1)) {a | 0 < a.1.1} :=
    contMDiffOn_const.sub (window_smooth.contMDiff.comp_contMDiffOn hr)
  have hs := (hd.contMDiff.comp_contMDiffOn hr).div₀ hL.contMDiffOn hz
  have hmain : ContMDiff 𝕌 (ModelWithCorners.tangent 𝕀) ∞ (fun a : (ℝ × ℝ) × TrineLevel ↦
      (⟨a.2, trineAdaptiveField a.2⟩ : TangentBundle 𝕀 TrineLevel)) :=
    trineAdaptiveField_adapted.contMDiff.comp contMDiff_snd
  have haux : ContMDiff 𝕌 (ModelWithCorners.tangent 𝕀) ∞ (fun a : (ℝ × ℝ) × TrineLevel ↦
      (⟨a.2, topAttachmentAuxField a.2⟩ : TangentBundle 𝕀 TrineLevel)) :=
    topAttachmentAuxField_adapted.contMDiff.comp contMDiff_snd
  exact (hc.smul_totalSpace hmain.contMDiffOn).add_sectionAlong (hs.smul_totalSpace haux.contMDiffOn)

theorem topAttachmentFieldAtLength_left {L t : ℝ} (hL : 0 < L) (ht : t ≤ 0) (q : TrineLevel) :
    topAttachmentFieldAtLength L t q = trineAdaptiveField q := by
  have h : t / L ≤ 0 := div_nonpos_of_nonpos_of_nonneg ht hL.le
  have hw : window (t / L) = 0 := by
    rw [window, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  rw [topAttachmentFieldAtLength, hw, dclock_left (by linarith), zero_div, sub_zero, one_smul,
    zero_smul, add_zero]

theorem topAttachmentFieldAtLength_right {L t : ℝ} (hL : 0 < L) (ht : L ≤ t) (q : TrineLevel) :
    topAttachmentFieldAtLength L t q = trineAdaptiveField q := by
  have h : 1 ≤ t / L := (le_div_iff₀ hL).2 (by rwa [one_mul])
  have hw : window (t / L) = 0 := by
    rw [window, Real.smoothTransition.zero_of_nonpos (show 3 * (1 - t / L) ≤ 0 by linarith), mul_zero]
  rw [topAttachmentFieldAtLength, hw, dclock_right (by linarith), zero_div, sub_zero, one_smul,
    zero_smul, add_zero]

def topAttachmentCurveAtLength (L t : ℝ) : TrineLevel := topAttachmentCurve (t / L)

theorem topAttachmentCurveAtLength_solves (L t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝕀 (topAttachmentCurveAtLength L) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (topAttachmentFieldAtLength L t (topAttachmentCurveAtLength L t))) := by
  have htime : HasDerivAt (fun u : ℝ ↦ u / L) (1 / L) t := (hasDerivAt_id t).div_const L
  have h := (topAttachmentCurve_solves (t / L)).comp t htime.hasFDerivAt.hasMFDerivAt
  have he : (1 : ℝ →L[ℝ] ℝ).smulRight
        (topAttachmentFieldAtLength L t (topAttachmentCurveAtLength L t)) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (topAttachmentField (t / L) (topAttachmentCurve (t / L))) ∘L
        .toSpanSingleton ℝ (1 / L) := by
    simp only [topAttachmentFieldAtLength, topAttachmentCurveAtLength, topAttachmentField,
      originalField_term_zero, zero_add]
    ext
    simp [smul_smul, div_eq_mul_inv, mul_comm]
  rw [he]
  exact h

theorem topAttachmentFieldAtLength_fixedLength_smooth (L : ℝ) :
    ContMDiff 𝕋 (ModelWithCorners.tangent 𝕀) ∞ (fun a : ℝ × TrineLevel ↦
      (⟨a.2, topAttachmentFieldAtLength L a.1 a.2⟩ : TangentBundle 𝕀 TrineLevel)) := by
  have ht : ContMDiff 𝕋 𝓘(ℝ, ℝ) ∞ (fun a : ℝ × TrineLevel ↦ a.1 / L) :=
    contMDiff_fst.div_const L
  have hcut : ContMDiff 𝕋 𝓘(ℝ, ℝ) ∞ (fun a : ℝ × TrineLevel ↦ 1 - window (a.1 / L)) :=
    contMDiff_const.sub (window_smooth.contMDiff.comp ht)
  have hd : ContDiff ℝ ∞ (deriv attachmentClock) :=
    (show ContDiff ℝ (∞ + 1) attachmentClock by simpa using attachmentClock_smooth).deriv'
  have hrate : ContMDiff 𝕋 𝓘(ℝ, ℝ) ∞
      (fun a : ℝ × TrineLevel ↦ deriv attachmentClock (a.1 / L) / L) :=
    (hd.contMDiff.comp ht).div_const L
  have hmain : ContMDiff 𝕋 (ModelWithCorners.tangent 𝕀) ∞ (fun a : ℝ × TrineLevel ↦
      (⟨a.2, trineAdaptiveField a.2⟩ : TangentBundle 𝕀 TrineLevel)) :=
    trineAdaptiveField_adapted.contMDiff.comp contMDiff_snd
  have haux : ContMDiff 𝕋 (ModelWithCorners.tangent 𝕀) ∞ (fun a : ℝ × TrineLevel ↦
      (⟨a.2, topAttachmentAuxField a.2⟩ : TangentBundle 𝕀 TrineLevel)) :=
    topAttachmentAuxField_adapted.contMDiff.comp contMDiff_snd
  exact (hcut.smul_totalSpace hmain).add_sectionAlong (hrate.smul_totalSpace haux)

theorem topAttachmentFieldAtLength_complete (L : ℝ) :
    IsCompleteVectorField (timeDependentSuspensionField (topAttachmentFieldAtLength L)) :=
  isCompleteVectorField_timeDependentSuspensionField
    ((topAttachmentFieldAtLength_fixedLength_smooth L).of_le (by simp)) isCompact_univ
    (fun _ _ h ↦ (h (mem_univ _)).elim)

theorem topAttachmentFlowAtLength_eq_curve (L t : ℝ) :
    timeDependentFlowOf (topAttachmentFieldAtLength L) 0 t p₃ = topAttachmentCurveAtLength L t := by
  have h := timeDependentFlowOf_eq_of_hasMFDerivAt
    ((topAttachmentFieldAtLength_fixedLength_smooth L).of_le (by simp))
    (γ := topAttachmentCurveAtLength L) (s := (0 : ℝ)) (t := t) (a := min 0 t - 1) (b := max 0 t + 1)
    (fun u _ ↦ topAttachmentCurveAtLength_solves L u)
    ⟨by linarith [min_le_left 0 t], by linarith [le_max_left 0 t]⟩
    ⟨by linarith [min_le_right 0 t], by linarith [le_max_right 0 t]⟩
  simpa only [topAttachmentCurveAtLength, zero_div, topAttachmentCurve_left 0 (by norm_num)] using h

theorem topAttachmentFlowAtLength_end {L : ℝ} (hL : 0 < L) :
    timeDependentFlowOf (topAttachmentFieldAtLength L) 0 L p₃ = p₀ := by
  rw [topAttachmentFlowAtLength_eq_curve, topAttachmentCurveAtLength, div_self hL.ne',
    topAttachmentCurve_right 1 (by norm_num)]

/-- Each positive-length equation joins the two actual marked evaluations. -/
theorem topAttachmentFlowAtLength_matches_selectedNullary
    (D : Family) (i : Fin 3) (upper : Bool) {L : ℝ} (hL : 0 < L) :
    timeDependentFlowOf (topAttachmentFieldAtLength L) 0 L (topCollisionTarget i upper).tree.eval =
      selectedNullaryMarkedEval D (movingTopNullaryEndpoint D i) := by
  rw [(topCollisionTarget_eval i upper).1, selectedNullaryMarkedEval_eq_minimum,
    topAttachmentFlowAtLength_end hL]

theorem topAttachedBeadAtLength_closedMaps_continuousOn (i : Fin 3) :
    ContinuousOn (fun a : ℝ × ℝ ↦ topAttachedBeadClosedMaps i (a.2 / a.1)) {a | 0 < a.1} :=
  (topAttachedBeadClosedMaps i).continuous.comp_continuousOn
    (continuous_snd.continuousOn.div continuous_fst.continuousOn fun _ h ↦ ne_of_gt h)

theorem topAttachedBeadAtLength_eval (i : Fin 3) (L t : ℝ) :
    (topAttachedBead i (t / L)).map.val.eval ((topAttachedBead i (t / L)).mark 0) =
      topAttachmentCurveAtLength L t :=
  topAttachedBead_eval i (t / L)

theorem topAttachedBeadAtLength_left (i : Fin 3) {L t : ℝ} (hL : 0 < L) (ht : t ≤ 0) :
    topAttachedBead i (t / L) = topCollisionDisc i :=
  topAttachedBead_left i (t / L) (div_nonpos_of_nonpos_of_nonneg ht hL.le)

theorem topAttachedBeadAtLength_right (i : Fin 3) {L t : ℝ} (hL : 0 < L) (ht : L ≤ t) :
    (topAttachedBead i (t / L)).Reparametrized (TriangleNullaryCarrier.normalizedRaw i).disc :=
  topAttachedBead_right i (t / L) ((le_div_iff₀ hL).2 (by rwa [one_mul]))

theorem topAttachmentAtLength_left_stable_ray (i : Fin 3) (upper : Bool) {L : ℝ} (hL : 0 < L)
    (t : Iic (0 : ℝ)) :
    topAttachmentCurveAtLength L t.val = adaptiveRay (Iic 0) (topCollisionTarget i upper).tree.eval t := by
  have ht := div_nonpos_of_nonpos_of_nonneg t.property hL.le
  rw [topAttachmentCurveAtLength, topAttachmentCurve_left _ (by linarith only [ht]),
    ← topAttachment_left_stable_ray]
  exact (topAttachmentCurve_left _ (by linarith only [show t.val ≤ 0 from t.property])).symm

theorem topAttachmentAtLength_right_nullary_ray (i : Fin 3) {L : ℝ} (hL : 0 < L)
    (t : Iic (0 : ℝ)) :
    topAttachmentCurveAtLength L (L - t.val) = (TriangleNullaryCarrier.normalizedRaw i).output.curve t := by
  have ht : t.val ≤ 0 := t.property
  have h : 1 ≤ (L - t.val) / L := (le_div_iff₀ hL).2 (by linarith only [ht])
  rw [topAttachmentCurveAtLength, topAttachmentCurve_right _ (by linarith only [h]),
    ← topAttachment_right_nullary_ray]
  exact (topAttachmentCurve_right _ (by linarith only [ht])).symm

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
