module

public import JainFirst.TiltedTorusLocal
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Symbolic vertex Jacobian

An infinitesimal diagonal rotation with axis `q` has velocity `q × pᵢ` in the trine.
Differentiating the three great-circle equations in these rotation coordinates gives the
displayed matrix. Its determinant is nonzero for every `0 < t² < 3`.
-/

@[expose] public noncomputable section

open Matrix WithLp

namespace JainFirst.TiltedTorus

/-- The Jacobian of the three circle equations in diagonal-rotation coordinates. -/
def vertexRotationJacobian (t : ℝ) (a b : Bool) : Matrix (Fin 3) (Fin 3) ℝ :=
  !![0, sign a, 0;
     sign b * ordinate t, -(sign a * (1 + t ^ 2) / 2), t * sign b * ordinate t;
     -(sign b * ordinate t), -(sign a * (1 + t ^ 2) / 2), t * sign b * ordinate t]

/-- Differentiating the circle constraints on the rotation orbit gives this Jacobian. -/
theorem vertexRotationJacobian_mulVec (t : ℝ) (a b : Bool) (q : Fin 3 → ℝ) :
    vertexRotationJacobian t a b *ᵥ q =
      ![(q ⨯₃ ofLp (vertexCoordinates t a b 0)) 2,
        (q ⨯₃ ofLp (vertexCoordinates t a b 1)) 2 -
          t * (q ⨯₃ ofLp (vertexCoordinates t a b 1)) 0,
        (q ⨯₃ ofLp (vertexCoordinates t a b 2)) 2 +
          t * (q ⨯₃ ofLp (vertexCoordinates t a b 2)) 0] := by
  ext i
  fin_cases i <;>
    simp [vertexRotationJacobian, vertexCoordinates, Matrix.mulVec, dotProduct,
      Fin.sum_univ_three, cross_apply] <;> ring

/-- The exact determinant of the vertex constraint Jacobian. -/
theorem det_vertexRotationJacobian (t : ℝ) (a b : Bool) :
    (vertexRotationJacobian t a b).det = -2 * sign a * t * ordinate t ^ 2 := by
  cases b <;> simp [vertexRotationJacobian, Matrix.det_fin_three, sign] <;> ring

/-- The Jacobian never vanishes throughout the explicitly allowed small-tilt interval. -/
theorem det_vertexRotationJacobian_ne_zero {t : ℝ} (ht0 : t ≠ 0) (ht : t ^ 2 < 3)
    (a b : Bool) : (vertexRotationJacobian t a b).det ≠ 0 := by
  rw [det_vertexRotationJacobian]
  have ha : sign a ≠ 0 := by cases a <;> norm_num [sign]
  have hr : ordinate t ≠ 0 := by
    exact ne_of_gt (div_pos (Real.sqrt_pos.2 (by linarith)) (by norm_num))
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) ha) ht0) (pow_ne_zero 2 hr)

end JainFirst.TiltedTorus
