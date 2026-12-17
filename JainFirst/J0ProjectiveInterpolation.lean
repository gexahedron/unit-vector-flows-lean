module

public import TauCeti.Geometry.Manifold.Instances.OnePoint.Moebius
public import Mathlib.Analysis.Complex.RemovableSingularity
import Mathlib.Analysis.Analytic.ChangeOrigin
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Projective interpolation through a simple collision

The matrix below sends the triple `∞, s z, -s z` to a prescribed triple. Dividing
the difference of the colliding factors by `z` removes the common vanishing factor
from the usual interpolation matrix. At a simple collision the resulting matrix
is invertible, including at the collision itself.
-/

public noncomputable section

open Complex Filter Function Matrix Metric Set TauCeti
open scoped Manifold MatrixGroups Topology

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

private theorem analyticAt_matrix_mul_two {A B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (hA : ∀ i j, AnalyticAt ℂ (fun w ↦ A w i j) z)
    (hB : ∀ i j, AnalyticAt ℂ (fun w ↦ B w i j) z) (i j : Fin 2) :
    AnalyticAt ℂ (fun w ↦ (A w * B w) i j) z := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))

/-- Matrix conjugation has analytic coefficients wherever the matrix family is
analytic and invertible. This uses an actual inverse, including at the collision. -/
theorem analyticAt_matrix_conjugation_two {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {z : ℂ}
    (hA : ∀ i j, AnalyticAt ℂ (fun w ↦ A w i j) z) (hd : (A z).det ≠ 0)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    AnalyticAt ℂ (fun w ↦ (A w * X * (A w)⁻¹) i j) z := by
  have hdet : AnalyticAt ℂ (fun w ↦ (A w).det) z := by
    simp only [Matrix.det_fin_two]
    exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))
  have hinv (k l : Fin 2) : AnalyticAt ℂ (fun w ↦ (A w)⁻¹ k l) z := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two,
      Matrix.smul_apply, smul_eq_mul]
    fin_cases k <;> fin_cases l <;> dsimp
    · exact (hdet.inv hd).mul (hA 1 1)
    · exact (hdet.inv hd).mul (hA 0 1).neg
    · exact (hdet.inv hd).mul (hA 1 0).neg
    · exact (hdet.inv hd).mul (hA 0 0)
  exact analyticAt_matrix_mul_two
    (analyticAt_matrix_mul_two (B := fun _ ↦ X) hA (fun _ _ ↦ analyticAt_const)) hinv i j

private theorem continuousWithinAt_matrix_mul_two
    {A B : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℂ} {z : ℂ}
    (hA : ∀ i j, ContinuousWithinAt (fun w ↦ A w i j) s z)
    (hB : ∀ i j, ContinuousWithinAt (fun w ↦ B w i j) s z) (i j : Fin 2) :
    ContinuousWithinAt (fun w ↦ (A w * B w) i j) s z := by
  simp only [Matrix.mul_apply, Fin.sum_univ_two]
  exact ((hA i 0).mul (hB 0 j)).add ((hA i 1).mul (hB 1 j))

/-- Matrix conjugation is continuous up to the boundary in every continuous local
invertible matrix realization. -/
theorem continuousWithinAt_matrix_conjugation_two
    {A : ℂ → Matrix (Fin 2) (Fin 2) ℂ} {s : Set ℂ} {z : ℂ}
    (hA : ∀ i j, ContinuousWithinAt (fun w ↦ A w i j) s z) (hd : (A z).det ≠ 0)
    (X : Matrix (Fin 2) (Fin 2) ℂ) (i j : Fin 2) :
    ContinuousWithinAt (fun w ↦ (A w * X * (A w)⁻¹) i j) s z := by
  have hdet : ContinuousWithinAt (fun w ↦ (A w).det) s z := by
    simp only [Matrix.det_fin_two]
    exact ((hA 0 0).mul (hA 1 1)).sub ((hA 0 1).mul (hA 1 0))
  have hinv (k l : Fin 2) : ContinuousWithinAt (fun w ↦ (A w)⁻¹ k l) s z := by
    simp only [Matrix.inv_def, Ring.inverse_eq_inv, Matrix.adjugate_fin_two,
      Matrix.smul_apply, smul_eq_mul]
    fin_cases k <;> fin_cases l <;> dsimp
    · exact (hdet.inv₀ hd).mul (hA 1 1)
    · exact (hdet.inv₀ hd).mul (hA 0 1).neg
    · exact (hdet.inv₀ hd).mul (hA 1 0).neg
    · exact (hdet.inv₀ hd).mul (hA 0 0)
  exact continuousWithinAt_matrix_mul_two
    (continuousWithinAt_matrix_mul_two (B := fun _ ↦ X) hA
      (fun _ _ ↦ continuousWithinAt_const)) hinv i j

/-- The interpolation matrix, with homogeneous coordinates `(x,y)` for the first
target factor and affine coordinates `b,c` for the colliding target factors. -/
def collisionInterpolationMatrix (s x y b c d : ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![x * d, s * (x * (b + c) - 2 * y * b * c);
    y * d, s * (2 * x - y * (b + c))]

/-- The determinant separates the simple collision factor from the two distinct
point conditions involving the first target factor. -/
theorem det_collisionInterpolationMatrix (s x y b c d : ℂ) :
    (collisionInterpolationMatrix s x y b c d).det =
      2 * s * d * (x - y * b) * (x - y * c) := by
  simp [collisionInterpolationMatrix, Matrix.det_fin_two]
  ring

/-- A divided difference is analytic at its centre when the original function is
analytic there. This gives the value at the collision, rather than a punctured germ. -/
theorem analyticAt_dslope_complex {f : ℂ → ℂ} {a : ℂ} (hf : AnalyticAt ℂ f a) :
    AnalyticAt ℂ (dslope f a) a := by
  let U := {z | AnalyticAt ℂ f z}
  have hU : IsOpen U := isOpen_analyticAt ℂ f
  have ha : a ∈ U := hf
  have hd : DifferentiableOn ℂ f U := fun z hz ↦ hz.differentiableAt.differentiableWithinAt
  exact ((Complex.differentiableOn_dslope (hU.mem_nhds ha)).2 hd).analyticOnNhd hU a ha

/-- The repaired interpolation matrix uses the divided difference of the two
colliding affine factors, with its derivative as the actual value at zero. -/
def repairedCollisionInterpolation (s : ℂ) (x y b c : ℂ → ℂ) (z : ℂ) :
    Matrix (Fin 2) (Fin 2) ℂ :=
  collisionInterpolationMatrix s (x z) (y z) (b z) (c z)
    (dslope (fun w ↦ b w - c w) 0 z)

/-- Every coefficient of the repaired matrix is analytic at a simple collision. -/
theorem analyticAt_repairedCollisionInterpolation (s : ℂ) (x y b c : ℂ → ℂ)
    (hx : AnalyticAt ℂ x 0) (hy : AnalyticAt ℂ y 0)
    (hb : AnalyticAt ℂ b 0) (hc : AnalyticAt ℂ c 0) (i j : Fin 2) :
    AnalyticAt ℂ (fun z ↦ repairedCollisionInterpolation s x y b c z i j) 0 := by
  have hd := analyticAt_dslope_complex (hb.sub hc)
  fin_cases i <;> fin_cases j <;>
    dsimp [repairedCollisionInterpolation, collisionInterpolationMatrix]
  · exact hx.mul hd
  · exact analyticAt_const.mul ((hx.mul (hb.add hc)).sub
      (((analyticAt_const.mul hy).mul hb).mul hc))
  · exact hy.mul hd
  · exact analyticAt_const.mul ((analyticAt_const.mul hx).sub (hy.mul (hb.add hc)))

/-- The repaired matrix is invertible at zero when the collision is simple and
the first target factor is distinct from the collision point. -/
theorem det_repairedCollisionInterpolation_zero_ne_zero (s : ℂ) (x y b c : ℂ → ℂ)
    (hs : s ≠ 0) (hbc : b 0 = c 0)
    (hsimple : deriv (fun z ↦ b z - c z) 0 ≠ 0)
    (hne : x 0 - y 0 * b 0 ≠ 0) :
    (repairedCollisionInterpolation s x y b c 0).det ≠ 0 := by
  rw [repairedCollisionInterpolation, det_collisionInterpolationMatrix, dslope_same, ← hbc]
  exact mul_ne_zero (mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) hs)
    hsimple) hne) hne

/-- The divided difference gives the exact collision difference off the centre. -/
theorem repairedCollisionInterpolation_difference (b c : ℂ → ℂ)
    (hbc : b 0 = c 0) {z : ℂ} (hz : z ≠ 0) :
    dslope (fun w ↦ b w - c w) 0 z * z = b z - c z := by
  rw [dslope_of_ne _ hz, slope]
  simp only [vsub_eq_sub, sub_zero, smul_eq_mul, hbc, sub_self]
  field_simp

/-- The first column of the interpolation matrix gives its value at infinity in
homogeneous coordinates. This statement also covers an infinite first target factor. -/
theorem collisionInterpolationMatrix_smul_infty (s x y b c d : ℂ)
    (hd : d ≠ 0) (hxy : ![x, y] ≠ (0 : Fin 2 → ℂ))
    (hdet : (collisionInterpolationMatrix s x y b c d).det ≠ 0) :
    GeneralLinearGroup.mkOfDetNeZero (collisionInterpolationMatrix s x y b c d) hdet •
      (OnePoint.infty : OnePoint ℂ) =
        (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk ℂ ![x, y] hxy) := by
  rw [OnePoint.smul_infty_eq_ite, OnePoint.equivProjectivization_symm_apply_mk]
  change (if y * d = 0 then (OnePoint.infty : OnePoint ℂ)
    else ((x * d / (y * d) : ℂ) : OnePoint ℂ)) =
    (if y = 0 then (OnePoint.infty : OnePoint ℂ) else ((y⁻¹ * x : ℂ) : OnePoint ℂ))
  by_cases hy : y = 0
  · simp [hy]
  · simp only [mul_eq_zero, hy, hd, or_self, ↓reduceIte, OnePoint.coe_injective.eq_iff]
    field_simp

/-- In homogeneous coordinates, distinctness from a finite point is the
nonvanishing of the corresponding two-column determinant. -/
theorem homogeneous_point_ne_coe_iff (x y b : ℂ)
    (hxy : ![x, y] ≠ (0 : Fin 2 → ℂ)) :
    (OnePoint.equivProjectivization ℂ).symm (Projectivization.mk ℂ ![x, y] hxy) ≠
      (b : OnePoint ℂ) ↔ x - y * b ≠ 0 := by
  rw [OnePoint.equivProjectivization_symm_apply_mk]
  dsimp
  by_cases hy : y = 0
  · have hx : x ≠ 0 := by
      intro hx
      apply hxy
      ext i
      fin_cases i <;> simp [hx, hy]
    simp [hy, hx]
  · simp [hy, OnePoint.coe_injective.eq_iff, inv_mul_eq_iff_eq_mul₀ hy, sub_eq_zero]

/-- The positive affine source factor is interpolated exactly. The displayed
nonvanishing hypotheses ensure that the formula represents a genuine Möbius map. -/
theorem collisionInterpolationMatrix_smul_pos (s x y b c d z : ℂ)
    (hs : s ≠ 0) (hd : d * z = b - c) (hc : x - y * c ≠ 0)
    (hdet : (collisionInterpolationMatrix s x y b c d).det ≠ 0) :
    GeneralLinearGroup.mkOfDetNeZero (collisionInterpolationMatrix s x y b c d) hdet •
      ((s * z : ℂ) : OnePoint ℂ) = (b : OnePoint ℂ) := by
  have hnum : x * d * (s * z) + s * (x * (b + c) - 2 * y * b * c) =
      b * (2 * s * (x - y * c)) := by
    calc
      _ = s * (x * (d * z) + (x * (b + c) - 2 * y * b * c)) := by ring
      _ = _ := by rw [hd]; ring
  have hden : y * d * (s * z) + s * (2 * x - y * (b + c)) =
      2 * s * (x - y * c) := by
    calc
      _ = s * (y * (d * z) + (2 * x - y * (b + c))) := by ring
      _ = _ := by rw [hd]; ring
  rw [OnePoint.smul_some_eq_ite]
  change (if y * d * (s * z) + s * (2 * x - y * (b + c)) = 0 then OnePoint.infty
    else ↑((x * d * (s * z) + s * (x * (b + c) - 2 * y * b * c)) /
      (y * d * (s * z) + s * (2 * x - y * (b + c))))) = (b : OnePoint ℂ)
  rw [hnum, hden, ite_eq_right (mul_ne_zero (mul_ne_zero (by norm_num) hs) hc),
    mul_div_cancel_right₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) hs) hc)]

/-- The negative affine source factor is interpolated exactly by the same matrix. -/
theorem collisionInterpolationMatrix_smul_neg (s x y b c d z : ℂ)
    (hs : s ≠ 0) (hd : d * z = b - c) (hb : x - y * b ≠ 0)
    (hdet : (collisionInterpolationMatrix s x y b c d).det ≠ 0) :
    GeneralLinearGroup.mkOfDetNeZero (collisionInterpolationMatrix s x y b c d) hdet •
      ((-(s * z) : ℂ) : OnePoint ℂ) = (c : OnePoint ℂ) := by
  have hnum : x * d * -(s * z) + s * (x * (b + c) - 2 * y * b * c) =
      c * (2 * s * (x - y * b)) := by
    calc
      _ = s * (-(x * (d * z)) + (x * (b + c) - 2 * y * b * c)) := by ring
      _ = _ := by rw [hd]; ring
  have hden : y * d * -(s * z) + s * (2 * x - y * (b + c)) =
      2 * s * (x - y * b) := by
    calc
      _ = s * (-(y * (d * z)) + (2 * x - y * (b + c))) := by ring
      _ = _ := by rw [hd]; ring
  rw [OnePoint.smul_some_eq_ite]
  change (if y * d * -(s * z) + s * (2 * x - y * (b + c)) = 0 then OnePoint.infty
    else ↑((x * d * -(s * z) + s * (x * (b + c) - 2 * y * b * c)) /
      (y * d * -(s * z) + s * (2 * x - y * (b + c))))) = (c : OnePoint ℂ)
  rw [hnum, hden, ite_eq_right (mul_ne_zero (mul_ne_zero (by norm_num) hs) hb),
    mul_div_cancel_right₀ _ (mul_ne_zero (mul_ne_zero (by norm_num) hs) hb)]

end JainFirst
