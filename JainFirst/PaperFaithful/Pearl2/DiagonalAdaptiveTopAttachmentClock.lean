module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopAttachmentOrbit
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumRays
public import TauCeti.Geometry.Manifold.Flow.TimeDependent
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import TauCeti.Geometry.Manifold.VectorBundle.Scalar
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumRays

/-! A smooth time-dependent attachment with the identical adapted field on both collars. -/

public noncomputable section

open Bundle Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "𝕋" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕀
local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "Φ" => trineAdaptiveField_adapted.flow
local notation "Ψ" => topAttachmentAuxField_adapted.flow

private def passageTime : ℝ := Classical.choose topAttachmentAuxField_exists_positive_time

private theorem passageTime_end : Ψ passageTime p₃ = p₀ :=
  (Classical.choose_spec topAttachmentAuxField_exists_positive_time).2

private def attachmentClock (t : ℝ) : ℝ := passageTime * Real.smoothTransition (5 * t - 2)

private def window (t : ℝ) : ℝ :=
  Real.smoothTransition (3 * t) * Real.smoothTransition (3 * (1 - t))

private theorem attachmentClock_smooth : ContDiff ℝ ∞ attachmentClock :=
  contDiff_const.mul (Real.smoothTransition.contDiff.comp (by fun_prop))

private theorem window_smooth : ContDiff ℝ ∞ window :=
  (Real.smoothTransition.contDiff.comp (by fun_prop)).mul
    (Real.smoothTransition.contDiff.comp (by fun_prop))

private theorem attachmentClock_left {t : ℝ} (h : t ≤ 2 / 5) : attachmentClock t = 0 := by
  rw [attachmentClock, Real.smoothTransition.zero_of_nonpos (by linarith), mul_zero]

private theorem attachmentClock_right {t : ℝ} (h : 3 / 5 ≤ t) : attachmentClock t = passageTime := by
  rw [attachmentClock, Real.smoothTransition.one_of_one_le (by linarith), mul_one]

private theorem dclock_left {t : ℝ} (h : t < 2 / 5) : deriv attachmentClock t = 0 := by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const t (0 : ℝ)).congr_of_eventuallyEq
  exact (gt_mem_nhds h).mono fun s hs ↦ attachmentClock_left hs.le

private theorem dclock_right {t : ℝ} (h : 3 / 5 < t) : deriv attachmentClock t = 0 := by
  apply HasDerivAt.deriv
  apply (hasDerivAt_const t passageTime).congr_of_eventuallyEq
  exact (lt_mem_nhds h).mono fun s hs ↦ attachmentClock_right hs.le

private theorem window_middle {t : ℝ} (h₁ : 1 / 3 ≤ t) (h₂ : t ≤ 2 / 3) : window t = 1 := by
  rw [window, Real.smoothTransition.one_of_one_le (by linarith),
    Real.smoothTransition.one_of_one_le (by linarith), one_mul]

/-- This is the literal varying attachment equation on the whole trine. -/
def topAttachmentField (t : ℝ) (q : TrineLevel) : TangentSpace 𝕀 q :=
  (1 - window t) • trineAdaptiveField q + deriv attachmentClock t • topAttachmentAuxField q

theorem topAttachmentField_smooth :
    ContMDiff 𝕋 (ModelWithCorners.tangent 𝕀) ∞ (fun a : ℝ × TrineLevel ↦
      (⟨a.2, topAttachmentField a.1 a.2⟩ : TangentBundle 𝕀 TrineLevel)) := by
  have hd : ContDiff ℝ ∞ (deriv attachmentClock) :=
    (show ContDiff ℝ (∞ + 1) attachmentClock by simpa using attachmentClock_smooth).deriv'
  have hmain : ContMDiff 𝕋 (ModelWithCorners.tangent 𝕀) ∞ (fun a : ℝ × TrineLevel ↦
      (⟨a.2, trineAdaptiveField a.2⟩ : TangentBundle 𝕀 TrineLevel)) :=
    trineAdaptiveField_adapted.contMDiff.comp contMDiff_snd
  have haux : ContMDiff 𝕋 (ModelWithCorners.tangent 𝕀) ∞ (fun a : ℝ × TrineLevel ↦
      (⟨a.2, topAttachmentAuxField a.2⟩ : TangentBundle 𝕀 TrineLevel)) :=
    topAttachmentAuxField_adapted.contMDiff.comp contMDiff_snd
  have hcut : ContMDiff 𝕋 𝓘(ℝ, ℝ) ∞ (fun a : ℝ × TrineLevel ↦ 1 - window a.1) :=
    contMDiff_const.sub (window_smooth.contMDiff.comp contMDiff_fst)
  have hrate : ContMDiff 𝕋 𝓘(ℝ, ℝ) ∞ (fun a : ℝ × TrineLevel ↦ deriv attachmentClock a.1) :=
    hd.contMDiff.comp contMDiff_fst
  exact (hcut.smul_totalSpace hmain).add_sectionAlong (hrate.smul_totalSpace haux)

theorem topAttachmentField_left (t : ℝ) (h : t ≤ 0) (q : TrineLevel) :
    topAttachmentField t q = trineAdaptiveField q := by
  have hw : window t = 0 := by
    rw [window, Real.smoothTransition.zero_of_nonpos (by linarith), zero_mul]
  rw [topAttachmentField, hw, dclock_left (by linarith), sub_zero, one_smul, zero_smul, add_zero]

theorem topAttachmentField_right (t : ℝ) (h : 1 ≤ t) (q : TrineLevel) :
    topAttachmentField t q = trineAdaptiveField q := by
  have hw : window t = 0 := by
    rw [window, Real.smoothTransition.zero_of_nonpos (show 3 * (1 - t) ≤ 0 by linarith), mul_zero]
  rw [topAttachmentField, hw, dclock_right (by linarith), sub_zero, one_smul, zero_smul, add_zero]

def topAttachmentCurve (t : ℝ) : TrineLevel := Ψ (attachmentClock t) p₃

theorem topAttachmentCurve_smooth : ContMDiff 𝓘(ℝ, ℝ) 𝕀 ∞ topAttachmentCurve :=
  topAttachmentAuxField_adapted.contMDiff_flow_uncurry.comp
    (attachmentClock_smooth.contMDiff.prodMk contMDiff_const)

theorem topAttachmentCurve_left (t : ℝ) (h : t ≤ 2 / 5) : topAttachmentCurve t = p₃ := by
  rw [topAttachmentCurve, attachmentClock_left h, Flow.map_zero_apply]

theorem topAttachmentCurve_right (t : ℝ) (h : 3 / 5 ≤ t) : topAttachmentCurve t = p₀ := by
  rw [topAttachmentCurve, attachmentClock_right h, passageTime_end]

private theorem originalField_term_zero (t : ℝ) :
    (1 - window t) • trineAdaptiveField (topAttachmentCurve t) = 0 := by
  by_cases h₁ : t ≤ 2 / 5
  · rw [topAttachmentCurve_left t h₁, trineAdaptiveField_adapted.eq_zero_of_mfderiv_eq_zero
      (trineShearMorsePoint_critical 3), smul_zero]
  by_cases h₂ : 3 / 5 ≤ t
  · rw [topAttachmentCurve_right t h₂, trineAdaptiveField_adapted.eq_zero_of_mfderiv_eq_zero
      (trineShearMorsePoint_critical 0), smul_zero]
  rw [window_middle (by linarith [lt_of_not_ge h₁]) (by linarith [lt_of_not_ge h₂]), sub_self, zero_smul]

/-- The actual moving attachment solves its nonautonomous equation at every time. -/
theorem topAttachmentCurve_solves (t : ℝ) : HasMFDerivAt 𝓘(ℝ, ℝ) 𝕀 topAttachmentCurve t
    ((1 : ℝ →L[ℝ] ℝ).smulRight (topAttachmentField t (topAttachmentCurve t))) := by
  have hclock : HasDerivAt attachmentClock (deriv attachmentClock t) t :=
    (attachmentClock_smooth.differentiable (by simp) t).hasDerivAt
  have h := (topAttachmentAuxField_adapted.isMIntegralCurve_flow p₃ (attachmentClock t)).comp t
    hclock.hasFDerivAt.hasMFDerivAt
  have he : (1 : ℝ →L[ℝ] ℝ).smulRight (topAttachmentField t (topAttachmentCurve t)) =
      (1 : ℝ →L[ℝ] ℝ).smulRight (topAttachmentAuxField (topAttachmentCurve t)) ∘L
        .toSpanSingleton ℝ (deriv attachmentClock t) := by
    ext
    simp [topAttachmentField, originalField_term_zero, smul_smul, mul_comm]
  rw [he]
  exact h

theorem topAttachmentField_complete : IsCompleteVectorField (timeDependentSuspensionField topAttachmentField) :=
  isCompleteVectorField_timeDependentSuspensionField
    (topAttachmentField_smooth.of_le (by simp)) isCompact_univ (fun _ _ h ↦ (h (mem_univ _)).elim)

theorem topAttachmentFlow_eq_curve (t : ℝ) :
    timeDependentFlowOf topAttachmentField 0 t p₃ = topAttachmentCurve t := by
  have h := timeDependentFlowOf_eq_of_hasMFDerivAt (topAttachmentField_smooth.of_le (by simp))
    (γ := topAttachmentCurve) (s := (0 : ℝ)) (t := t) (a := min 0 t - 1) (b := max 0 t + 1)
    (fun u _ ↦ topAttachmentCurve_solves u)
    ⟨by linarith [min_le_left 0 t], by linarith [le_max_left 0 t]⟩
    ⟨by linarith [min_le_right 0 t], by linarith [le_max_right 0 t]⟩
  rw [topAttachmentCurve_left 0 (by norm_num)] at h
  exact h

theorem topAttachmentFlow_end : timeDependentFlowOf topAttachmentField 0 1 p₃ = p₀ := by
  rw [topAttachmentFlow_eq_curve, topAttachmentCurve_right 1 (by norm_num)]

theorem topAttachmentCurve_stationary_left (t : Iic (0 : ℝ)) :
    topAttachmentCurve t.val = adaptiveRay (Iic 0) p₃ t := by
  have ht : t.val ≤ 0 := t.property
  rw [topAttachmentCurve_left _ (by linarith only [ht])]
  change p₃ = Φ t.val p₃
  exact (trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero (trineShearMorsePoint_critical 3) t.val).symm

theorem topAttachmentCurve_stationary_right (t : Ici (0 : ℝ)) :
    topAttachmentCurve (1 + t.val) = adaptiveRay (Ici 0) p₀ t := by
  have ht : 0 ≤ t.val := t.property
  rw [topAttachmentCurve_right _ (by linarith only [ht])]
  change p₀ = Φ t.val p₀
  exact (trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero (trineShearMorsePoint_critical 0) t.val).symm

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
