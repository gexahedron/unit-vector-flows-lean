module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopAttachmentClock
public import JainFirst.J0TriangleRotations
public import JainFirst.PaperFaithful.Pearl2.MorseProjectiveTrineInverse
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveTrineInverse
import TauCeti.Geometry.Manifold.SmoothEmbedding.Basic
import Mathlib.Analysis.Matrix.Normed

/-! Smooth physical rotations taking the top marked evaluation to the common minimum. -/

public noncomputable section

open Bundle Function Matrix Projectivization TauCeti
open JainFirst.Floer
open scoped ContDiff Manifold LinearAlgebra.Projectivization Matrix.Norms.Elementwise

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2250000

local notation "𝕀" => 𝓘(ℝ, Fin 3 → ℝ)
local notation "𝕋" => ModelWithCorners.prod 𝓘(ℝ, ℝ) 𝕀
local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "H" => trineHomeomorphSO3
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ
local notation "Mat₃" => Matrix (Fin 3) (Fin 3) ℝ

def topCommonFrame (t : ℝ) : SO₃ := H (topAttachmentCurve t) * (H p₃)⁻¹

def topCommonRotation (t : ℝ) : TriangleRotationGroup :=
  SU2.psuEquivSO3.symm (topCommonFrame t)

/-- The physical point map on the exact trine, with its literal inverse. -/
@[expose] def topCommonTrineEquiv (t : ℝ) : TrineLevel ≃ TrineLevel where
  toFun p := trineHomeomorphSO3.symm (topCommonFrame t * H p)
  invFun p := trineHomeomorphSO3.symm ((topCommonFrame t)⁻¹ * H p)
  left_inv p := by simp [← mul_assoc]
  right_inv p := by simp [← mul_assoc]

theorem topCommonTrineEquiv_apply (t : ℝ) (p : TrineLevel) :
    topCommonTrineEquiv t p = triangleProjectiveRotationPoint (topCommonRotation t) p := by
  apply trineHomeomorphSO3.injective
  rw [trineHomeomorphSO3_triangleProjectiveRotationPoint, topCommonRotation,
    ContinuousMulEquiv.apply_symm_apply]
  exact trineHomeomorphSO3.apply_symm_apply _

theorem topCommonTrineEquiv_mark (t : ℝ) : topCommonTrineEquiv t p₃ = topAttachmentCurve t := by
  apply trineHomeomorphSO3.injective
  change H (trineHomeomorphSO3.symm ((H (topAttachmentCurve t) * (H p₃)⁻¹) * H p₃)) = H (topAttachmentCurve t)
  simp [mul_assoc]

theorem topCommonFrame_left {t : ℝ} (ht : t ≤ 0) : topCommonFrame t = 1 := by
  rw [topCommonFrame, topAttachmentCurve_left _ (by linarith only [ht]), mul_inv_cancel]

theorem topCommonFrame_right {t : ℝ} (ht : 1 ≤ t) : topCommonFrame t = topCommonFrame 1 := by
  rw [topCommonFrame, topCommonFrame, topAttachmentCurve_right _ (by linarith only [ht]),
    topAttachmentCurve_right 1 (by norm_num)]

theorem topCommonTrineEquiv_left {t : ℝ} (ht : t ≤ 0) :
    topCommonTrineEquiv t = Equiv.refl TrineLevel := by
  ext p : 1
  change trineHomeomorphSO3.symm (topCommonFrame t * H p) = p
  rw [topCommonFrame_left ht, one_mul, trineHomeomorphSO3.symm_apply_apply]

theorem topCommonTrineEquiv_endpoint : topCommonTrineEquiv 1 p₃ = p₀ := by
  rw [topCommonTrineEquiv_mark, topAttachmentCurve_right 1 (by norm_num)]

section SmoothFrames

variable {E K N : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [TopologicalSpace K]
  {I : ModelWithCorners ℝ E K} [TopologicalSpace N] [ChartedSpace K N]

private theorem contMDiff_frame_mul {a b : N → Mat₃}
    (ha : ContMDiff I 𝓘(ℝ, Mat₃) ∞ a) (hb : ContMDiff I 𝓘(ℝ, Mat₃) ∞ b) :
    ContMDiff I 𝓘(ℝ, Mat₃) ∞ (fun x ↦ a x * b x) := by
  apply contMDiff_pi_module_iff.2
  intro i
  apply contMDiff_pi_module_iff.2
  intro j
  simp only [Matrix.mul_apply]
  exact ContMDiff.sum (fun k _ ↦
    (contMDiff_pi_module_iff.1 (contMDiff_pi_module_iff.1 ha i) k).mul
      (contMDiff_pi_module_iff.1 (contMDiff_pi_module_iff.1 hb k) j))

private theorem contMDiff_frame_inv {a : N → SO₃}
    (ha : ContMDiff I 𝓘(ℝ, Mat₃) ∞ (fun x ↦ (a x : Mat₃))) :
    ContMDiff I 𝓘(ℝ, Mat₃) ∞ (fun x ↦ (((a x)⁻¹ : SO₃) : Mat₃)) := by
  apply contMDiff_pi_module_iff.2
  intro i
  apply contMDiff_pi_module_iff.2
  intro j
  refine (contMDiff_pi_module_iff.1 (contMDiff_pi_module_iff.1 ha j) i).congr ?_
  intro x
  rw [← Matrix.star_eq_inv, Matrix.specialUnitaryGroup.coe_star]
  simp [Matrix.star_apply]

private theorem frameLift_smooth {a : N → SO₃}
    (ha : ContMDiff I 𝓘(ℝ, Mat₃) ∞ (fun x ↦ (a x : Mat₃))) :
    ContMDiff I 𝕀 ∞ (fun x ↦ trineHomeomorphSO3.symm (a x)) := by
  have hP : ContMDiff I 𝓘(ℝ, Matrix (Fin 4) (Fin 4) ℝ) ∞
      (fun x ↦ quaternionProjectorOfRotation (a x)) :=
    contDiff_quaternionProjectorOfRotation.contMDiff.comp ha
  have hPV : ContMDiff I 𝓘(ℝ, Fin 4 × Fin 4 → ℝ) ∞
      (fun x ↦ fun q : Fin 4 × Fin 4 ↦ quaternionProjectorOfRotation (a x) q.1 q.2) :=
    contMDiff_pi_module_iff.2 fun q ↦
      contMDiff_pi_module_iff.1 (contMDiff_pi_module_iff.1 hP q.1) q.2
  have hQ : ContMDiff I 𝕀 ∞ (fun x ↦ projectiveTrineHomeomorph.symm (trineHomeomorphSO3.symm (a x))) := by
    apply (Projectivization.isSmoothEmbedding_projector (n := 3) (r := ∞)
      (by simp)).contMDiff_iff_comp.2
    convert hPV using 1
    funext x q
    have h := congrFun₂ (quaternionProjectorOfRotation_trine (trineHomeomorphSO3.symm (a x))) q.1 q.2
    rw [trineHomeomorphSO3.apply_symm_apply] at h
    exact h.symm
  refine (projectiveTrineDiffeomorph.contMDiff.comp hQ).congr fun x ↦ ?_
  exact (projectiveTrineHomeomorph.apply_symm_apply (trineHomeomorphSO3.symm (a x))).symm

end SmoothFrames

private theorem topCommonFrame_smooth :
    ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, Mat₃) ∞ (fun t ↦ (topCommonFrame t : Mat₃)) :=
  contMDiff_frame_mul (contMDiff_trineRotationMatrix.comp topAttachmentCurve_smooth) contMDiff_const

theorem topCommonTrineEquiv_smooth :
    ContMDiff 𝕋 𝕀 ∞ (fun a : ℝ × TrineLevel ↦ topCommonTrineEquiv a.1 a.2) := by
  apply frameLift_smooth (a := fun a : ℝ × TrineLevel ↦ topCommonFrame a.1 * H a.2)
  exact contMDiff_frame_mul (topCommonFrame_smooth.comp contMDiff_fst)
    (contMDiff_trineRotationMatrix.comp contMDiff_snd)

theorem topCommonTrineEquiv_inverse_smooth :
    ContMDiff 𝕋 𝕀 ∞ (fun a : ℝ × TrineLevel ↦ (topCommonTrineEquiv a.1).symm a.2) := by
  apply frameLift_smooth (a := fun a : ℝ × TrineLevel ↦ (topCommonFrame a.1)⁻¹ * H a.2)
  exact contMDiff_frame_mul ((contMDiff_frame_inv topCommonFrame_smooth).comp contMDiff_fst)
    (contMDiff_trineRotationMatrix.comp contMDiff_snd)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
