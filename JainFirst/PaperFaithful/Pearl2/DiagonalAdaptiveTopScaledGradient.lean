module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopAttachmentGradient
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionNullaryRay
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopAttachmentClock
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopAttachmentGradient
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopAttachmentLength
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionNullaryRay

/-! The stretched and reflected fields are gradients for actual varying Morse data. -/

public noncomputable section

open Bundle Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "𝕋" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕀

def topAttachmentPotentialAtLength (L t : ℝ) : TrineLevel → ℝ :=
  (1 - window (t / L)) • trineShearMorseFunction +
    (deriv attachmentClock (t / L) / L) • topAttachmentMorseFunction

theorem topAttachmentPotentialAtLength_smooth (L : ℝ) :
    ContMDiff 𝕋 𝓘(ℝ, ℝ) ∞ (fun a : ℝ × TrineLevel ↦ topAttachmentPotentialAtLength L a.1 a.2) := by
  have ht : ContMDiff 𝕋 𝓘(ℝ, ℝ) ∞ (fun a : ℝ × TrineLevel ↦ a.1 / L) := contMDiff_fst.div_const L
  have hmain : ContMDiff 𝕋 𝓘(ℝ, ℝ) ∞ (fun a : ℝ × TrineLevel ↦ trineShearMorseFunction a.2) :=
    trineShearMorseFunction_isMorse.contMDiff.comp contMDiff_snd
  have haux : ContMDiff 𝕋 𝓘(ℝ, ℝ) ∞ (fun a : ℝ × TrineLevel ↦ topAttachmentMorseFunction a.2) :=
    topAttachmentMorseFunction_isMorse.contMDiff.comp contMDiff_snd
  have hw : ContMDiff 𝕋 𝓘(ℝ, ℝ) ∞ (fun a : ℝ × TrineLevel ↦ window (a.1 / L)) :=
    window_smooth.contMDiff.comp ht
  have hd : ContDiff ℝ ∞ (deriv attachmentClock) :=
    (show ContDiff ℝ (∞ + 1) attachmentClock by simpa using attachmentClock_smooth).deriv'
  have hc : ContMDiff 𝕋 𝓘(ℝ, ℝ) ∞
      (fun a : ℝ × TrineLevel ↦ deriv attachmentClock (a.1 / L) / L) :=
    (hd.contMDiff.comp ht).div_const L
  exact ((contMDiff_const.sub hw).mul hmain).add (hc.mul haux)

theorem topAttachmentPotentialAtLength_collars (L t : ℝ) (h : t / L ≤ 0 ∨ 1 ≤ t / L) :
    topAttachmentPotentialAtLength L t = trineShearMorseFunction := by
  have hh : window (t / L) = 0 ∧ deriv attachmentClock (t / L) = 0 := by
    rcases h with h | h
    · exact ⟨by rw [window, Real.smoothTransition.zero_of_nonpos (by linarith only [h]), zero_mul],
        dclock_left (by linarith only [h])⟩
    · exact ⟨by rw [window, Real.smoothTransition.zero_of_nonpos
          (show 3 * (1 - t / L) ≤ 0 by linarith only [h]), mul_zero], dclock_right (by linarith only [h])⟩
  simp [topAttachmentPotentialAtLength, hh.1, hh.2]

private theorem dclock_of_window_ne_one {t : ℝ} (ht : window t ≠ 1) : deriv attachmentClock t = 0 := by
  by_cases hl : t < 2 / 5
  · exact dclock_left hl
  by_cases hr : 3 / 5 < t
  · exact dclock_right hr
  exact (ht (window_middle (by linarith only [le_of_not_gt hl]) (by linarith only [le_of_not_gt hr]))).elim

theorem topAttachmentFieldAtLength_eq_neg_gradient (L t : ℝ) (q : TrineLevel) :
    letI : RiemannianBundle (fun p : TrineLevel ↦ TangentSpace 𝕀 p) :=
      ⟨(topAttachmentMetric (t / L)).toRiemannianMetric⟩;
    -Manifold.mgradient 𝕀 (topAttachmentPotentialAtLength L t) q = topAttachmentFieldAtLength L t q := by
  let : RiemannianBundle (fun p : TrineLevel ↦ TangentSpace 𝕀 p) :=
    ⟨(topAttachmentMetric (t / L)).toRiemannianMetric⟩
  change -Manifold.mgradient 𝕀 (topAttachmentPotentialAtLength L t) q = _
  by_cases hw : window (t / L) = 1
  · have hp : topAttachmentPotentialAtLength L t = L⁻¹ • topAttachmentPotential (t / L) := by
      simp only [topAttachmentPotentialAtLength, topAttachmentPotential, hw, sub_self, zero_smul, zero_add]
      simp [div_eq_mul_inv, mul_comm, smul_smul]
    have hf : topAttachmentFieldAtLength L t q = L⁻¹ • topAttachmentField (t / L) q := by
      simp only [topAttachmentFieldAtLength, topAttachmentField, hw, sub_self, zero_smul, zero_add]
      simp [div_eq_mul_inv, mul_comm, smul_smul]
    rw [hp, Manifold.mgradient_smul, Pi.smul_apply, ← smul_neg, topAttachmentField_eq_neg_gradient, hf]
  have hd := dclock_of_window_ne_one hw
  have hp : topAttachmentPotentialAtLength L t = topAttachmentPotential (t / L) := by
    simp [topAttachmentPotentialAtLength, topAttachmentPotential, hd]
  have hf : topAttachmentFieldAtLength L t q = topAttachmentField (t / L) q := by
    simp [topAttachmentFieldAtLength, topAttachmentField, hd]
  rw [hp, hf]
  exact topAttachmentField_eq_neg_gradient (t / L) q

theorem topCollisionNullaryField_eq_neg_gradient (t : ℝ) (q : TrineLevel) :
    letI : RiemannianBundle (fun p : TrineLevel ↦ TangentSpace 𝕀 p) :=
      ⟨(topAttachmentMetric (t / (-1))).toRiemannianMetric⟩;
    -Manifold.mgradient 𝕀 (topAttachmentPotentialAtLength (-1) t) q = topCollisionNullaryField t q :=
  topAttachmentFieldAtLength_eq_neg_gradient (-1) t q

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
