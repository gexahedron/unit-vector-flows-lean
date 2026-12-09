module

public import JainFirst.PaperFaithful.Pearl2.TopUnaryFrames
import all JainFirst.PaperFaithful.Pearl2.MorseProjectiveTrineInverse

/-!
# The physical trine frame in homogeneous quaternion coordinates

The explicit polynomial multiplication gives the actual frame product
on real projective three-space.
-/

public noncomputable section

open Function Matrix Projectivization TauCeti
open scoped LinearAlgebra.Projectivization

namespace JainFirst.PaperFaithful.Pearl2.MiddleUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

@[expose] def quaternionProduct (a b : Fin 4 → ℝ) : Fin 4 → ℝ :=
  ![a 0 * b 0 - a 1 * b 1 - a 2 * b 2 - a 3 * b 3,
    a 0 * b 1 + a 1 * b 0 + a 2 * b 3 - a 3 * b 2,
    a 0 * b 2 - a 1 * b 3 + a 2 * b 0 + a 3 * b 1,
    a 0 * b 3 + a 1 * b 2 - a 2 * b 1 + a 3 * b 0]

private def frameNumerator (v : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![v 0 ^ 2 - v 1 ^ 2 - v 2 ^ 2 + v 3 ^ 2,
      2 * (v 0 * v 1 + v 2 * v 3), 2 * (v 1 * v 3 - v 0 * v 2);
    2 * (v 2 * v 3 - v 0 * v 1), v 0 ^ 2 - v 1 ^ 2 + v 2 ^ 2 - v 3 ^ 2,
      2 * (v 0 * v 3 + v 1 * v 2);
    2 * (v 1 * v 3 + v 0 * v 2), 2 * (v 1 * v 2 - v 0 * v 3),
      v 0 ^ 2 + v 1 ^ 2 - v 2 ^ 2 - v 3 ^ 2]

private def homogeneousFrame (v : Fin 4 → ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  (v ⬝ᵥ v)⁻¹ • frameNumerator v

private theorem quaternionProduct_dot (a b : Fin 4 → ℝ) :
    quaternionProduct a b ⬝ᵥ quaternionProduct a b = (a ⬝ᵥ a) * (b ⬝ᵥ b) := by
  simp [quaternionProduct, dotProduct, Fin.sum_univ_four]
  ring

theorem quaternionProduct_ne_zero {a b : Fin 4 → ℝ} (ha : a ≠ 0) (hb : b ≠ 0) :
    quaternionProduct a b ≠ 0 := by
  intro h
  have hdot := quaternionProduct_dot a b
  rw [h, dotProduct_zero] at hdot
  exact (mul_ne_zero (dotProduct_self_eq_zero.not.mpr ha)
    (dotProduct_self_eq_zero.not.mpr hb)) hdot.symm

private theorem frameNumerator_mul (a b : Fin 4 → ℝ) :
    frameNumerator (quaternionProduct a b) = frameNumerator a * frameNumerator b := by
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [frameNumerator, quaternionProduct, Matrix.mul_apply, Fin.sum_univ_three] <;> ring

private theorem homogeneousFrame_mul (a b : Fin 4 → ℝ) :
    homogeneousFrame (quaternionProduct a b) = homogeneousFrame a * homogeneousFrame b := by
  simp only [homogeneousFrame, quaternionProduct_dot, frameNumerator_mul, mul_inv,
    Matrix.smul_mul, Matrix.mul_smul, smul_smul]
  rw [mul_comm ((a ⬝ᵥ a)⁻¹) ((b ⬝ᵥ b)⁻¹)]

private def recoverRotation (P : Matrix (Fin 4) (Fin 4) ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![P 0 0 - P 1 1 - P 2 2 + P 3 3, 2 * (P 0 1 + P 2 3), 2 * (P 1 3 - P 0 2);
    2 * (P 2 3 - P 0 1), P 0 0 - P 1 1 + P 2 2 - P 3 3, 2 * (P 0 3 + P 1 2);
    2 * (P 1 3 + P 0 2), 2 * (P 1 2 - P 0 3), P 0 0 + P 1 1 - P 2 2 - P 3 3]

private theorem recoverRotation_left (R : Matrix (Fin 3) (Fin 3) ℝ) :
    recoverRotation (quaternionProjectorOfRotation R) = R := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [recoverRotation, quaternionProjectorOfRotation] <;> ring

private theorem actualFrame (v : Fin 4 → ℝ) (hv : v ≠ 0) :
    (projectiveRotationHomeomorph (Projectivization.mk ℝ v hv) : Matrix (Fin 3) (Fin 3) ℝ) =
      homogeneousFrame v := by
  rw [← recoverRotation_left (projectiveRotationHomeomorph (Projectivization.mk ℝ v hv) :
    Matrix (Fin 3) (Fin 3) ℝ), quaternionProjectorOfRotation_projective, projector_mk]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [recoverRotation, rankOneProjector_apply, homogeneousFrame, frameNumerator,
      Matrix.smul_apply, smul_eq_mul, div_eq_mul_inv] <;> ring

/-- Quaternion multiplication on homogeneous representatives agrees with
composition of their actual frame rotations. -/
theorem projectiveRotation_mul (a b : Fin 4 → ℝ) (ha : a ≠ 0) (hb : b ≠ 0) :
    projectiveRotationHomeomorph (Projectivization.mk ℝ (quaternionProduct a b)
      (quaternionProduct_ne_zero ha hb)) =
      projectiveRotationHomeomorph (Projectivization.mk ℝ a ha) *
        projectiveRotationHomeomorph (Projectivization.mk ℝ b hb) := by
  apply Subtype.ext
  change (projectiveRotationHomeomorph _ : Matrix (Fin 3) (Fin 3) ℝ) =
    (projectiveRotationHomeomorph _ : Matrix (Fin 3) (Fin 3) ℝ) *
      (projectiveRotationHomeomorph _ : Matrix (Fin 3) (Fin 3) ℝ)
  rw [actualFrame, actualFrame, actualFrame, homogeneousFrame_mul]

end JainFirst.PaperFaithful.Pearl2.MiddleUnary
