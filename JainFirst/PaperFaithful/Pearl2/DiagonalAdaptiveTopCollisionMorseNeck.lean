module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionNullaryRay
import TauCeti.Geometry.Manifold.VectorBundle.Translate
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopAttachmentClock
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionNullaryRay
import all Mathlib.Geometry.Manifold.IsManifold.Basic
import all Mathlib.Topology.Algebra.Module.ContinuousLinearMap.Basic

/-! The two physical collared rays join by an exact finite Morse neck. -/

public noncomputable section

open Bundle Filter Function Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "𝕋" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕀
local notation "𝕌" => ModelWithCorners.prod (ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ)) 𝕀
local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "Γ" => topAttachmentCurveAtLength (-1)

/-- Separate the two collared perturbations by a segment of the exact
original field. Time zero is at the constant root, and time L at the bead. -/
def topCollisionMorseNeckField (L t : ℝ) (q : TrineLevel) : TangentSpace 𝕀 q :=
  topAttachmentField t q + (topCollisionNullaryField (t - L) q - trineAdaptiveField q)

theorem topCollisionMorseNeckField_smooth :
    ContMDiff 𝕌 (ModelWithCorners.tangent 𝕀) ∞ (fun a : (ℝ × ℝ) × TrineLevel ↦
      (⟨a.2, topCollisionMorseNeckField a.1.1 a.1.2 a.2⟩ : TangentBundle 𝕀 TrineLevel)) := by
  have hL : ContMDiff 𝕌 𝓘(ℝ, ℝ) ∞ (fun a : (ℝ × ℝ) × TrineLevel ↦ a.1.1) :=
    contMDiff_fst.comp contMDiff_fst
  have ht : ContMDiff 𝕌 𝓘(ℝ, ℝ) ∞ (fun a : (ℝ × ℝ) × TrineLevel ↦ a.1.2) :=
    contMDiff_snd.comp contMDiff_fst
  have haux := topCollisionNullaryField_smooth.comp ((ht.sub hL).prodMk contMDiff_snd)
  have hfor := topAttachmentField_smooth.comp (ht.prodMk contMDiff_snd)
  have hbase : ContMDiff 𝕌 (ModelWithCorners.tangent 𝕀) ∞ (fun a : (ℝ × ℝ) × TrineLevel ↦
      (⟨a.2, trineAdaptiveField a.2⟩ : TangentBundle 𝕀 TrineLevel)) :=
    trineAdaptiveField_adapted.contMDiff.comp contMDiff_snd
  exact hfor.add_sectionAlong (haux.sub_sectionAlong hbase)

private theorem neckField_fixedLength_smooth (L : ℝ) :
    ContMDiff 𝕋 (ModelWithCorners.tangent 𝕀) ∞ (fun a : ℝ × TrineLevel ↦
      (⟨a.2, topCollisionMorseNeckField L a.1 a.2⟩ : TangentBundle 𝕀 TrineLevel)) :=
  topCollisionMorseNeckField_smooth.comp ((contMDiff_const.prodMk contMDiff_fst).prodMk contMDiff_snd)

theorem topCollisionMorseNeckField_complete (L : ℝ) :
    IsCompleteVectorField (timeDependentSuspensionField (topCollisionMorseNeckField L)) :=
  isCompleteVectorField_timeDependentSuspensionField
    ((neckField_fixedLength_smooth L).of_le (by simp)) isCompact_univ
    (fun _ _ h ↦ (h (mem_univ _)).elim)

theorem topCollisionMorseNeckField_left {L t : ℝ} (ht : t ≤ L - 1) (q : TrineLevel) :
    topCollisionMorseNeckField L t q = topAttachmentField t q := by
  rw [topCollisionMorseNeckField, topCollisionNullaryField_left (by linarith only [ht]), sub_self, add_zero]

theorem topCollisionMorseNeckField_right {L t : ℝ} (ht : 1 ≤ t) (q : TrineLevel) :
    topCollisionMorseNeckField L t q = topCollisionNullaryField (t - L) q := by
  rw [topCollisionMorseNeckField, topAttachmentField_right _ ht]
  abel

/-- The actual ray is constant at the minimum between the two collars. -/
def topCollisionMorseNeckCurve (L t : ℝ) : TrineLevel :=
  if t ≤ L / 2 then topAttachmentCurve t else Γ (t - L)

theorem topCollisionMorseNeckCurve_left {L t : ℝ} (hL : 2 < L) (ht : t ≤ L - 1) :
    topCollisionMorseNeckCurve L t = topAttachmentCurve t := by
  by_cases he : t ≤ L / 2
  · exact ite_eq_left he
  rw [topCollisionMorseNeckCurve, ite_eq_right he, reverseCurve_left (by linarith only [ht])]
  exact (topAttachmentCurve_right _ (by linarith only [hL, lt_of_not_ge he])).symm

theorem topCollisionMorseNeckCurve_right {L t : ℝ} (hL : 2 < L) (ht : 1 ≤ t) :
    topCollisionMorseNeckCurve L t = Γ (t - L) := by
  by_cases he : t ≤ L / 2
  · rw [topCollisionMorseNeckCurve, ite_eq_left he, topAttachmentCurve_right _ (by linarith only [ht])]
    exact (reverseCurve_left (by linarith only [hL, he])).symm
  · exact ite_eq_right he

theorem topCollisionMorseNeckCurve_middle {L t : ℝ} (hL : 2 < L) (ht₁ : 1 ≤ t) (ht₂ : t ≤ L - 1) :
    topCollisionMorseNeckCurve L t = p₀ := by
  rw [topCollisionMorseNeckCurve_left hL ht₂, topAttachmentCurve_right _ (by linarith only [ht₁])]

theorem topCollisionMorseNeckCurve_solves {L : ℝ} (hL : 2 < L) (t : ℝ) :
    HasMFDerivAt 𝓘(ℝ, ℝ) 𝕀 (topCollisionMorseNeckCurve L) t
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (topCollisionMorseNeckField L t (topCollisionMorseNeckCurve L t))) := by
  by_cases ht : t < L - 1
  · have he : topCollisionMorseNeckCurve L =ᶠ[𝓝 t] topAttachmentCurve :=
      (gt_mem_nhds ht).mono fun _ hu ↦ topCollisionMorseNeckCurve_left hL hu.le
    rw [topCollisionMorseNeckCurve_left hL ht.le, topCollisionMorseNeckField_left ht.le]
    exact (topAttachmentCurve_solves t).congr_of_eventuallyEq_abuse he
  have ht' : 1 < t := by linarith only [hL, le_of_not_gt ht]
  have he : topCollisionMorseNeckCurve L =ᶠ[𝓝 t] fun u ↦ Γ (u - L) :=
    (lt_mem_nhds ht').mono fun _ hu ↦ topCollisionMorseNeckCurve_right hL hu.le
  have hshift : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun u : ℝ ↦ u - L) t (1 : ℝ →L[ℝ] ℝ) :=
    ((hasFDerivAt_id t).sub_const L).hasMFDerivAt
  have hm := (topAttachmentCurveAtLength_solves (-1) (t - L)).comp t hshift
  rw [topCollisionMorseNeckCurve_right hL ht'.le, topCollisionMorseNeckField_right ht'.le]
  apply HasMFDerivAt.congr_of_eventuallyEq_abuse _ he
  apply hm.congr_mfderiv
  apply ContinuousLinearMap.ext
  intro r
  change ℝ at r
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.one_def, topCollisionNullaryField]
  rfl

theorem topCollisionMorseNeckFlow_eq_curve {L : ℝ} (hL : 2 < L) (t : ℝ) :
    timeDependentFlowOf (topCollisionMorseNeckField L) 0 t p₃ = topCollisionMorseNeckCurve L t := by
  have h := timeDependentFlowOf_eq_of_hasMFDerivAt ((neckField_fixedLength_smooth L).of_le (by simp))
    (γ := topCollisionMorseNeckCurve L) (s := (0 : ℝ)) (t := t) (a := min 0 t - 1) (b := max 0 t + 1)
    (fun u _ ↦ topCollisionMorseNeckCurve_solves hL u)
    ⟨by linarith [min_le_left 0 t], by linarith [le_max_left 0 t]⟩
    ⟨by linarith [min_le_right 0 t], by linarith [le_max_right 0 t]⟩
  rwa [topCollisionMorseNeckCurve_left hL (by linarith only [hL]),
    topAttachmentCurve_left 0 (by norm_num)] at h

theorem topCollisionMorseNeckFlow_end {L : ℝ} (hL : 2 < L) :
    timeDependentFlowOf (topCollisionMorseNeckField L) 0 L p₃ = p₃ := by
  rw [topCollisionMorseNeckFlow_eq_curve hL, topCollisionMorseNeckCurve_right hL (by linarith only [hL]),
    sub_self, reverseCurve_zero]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
