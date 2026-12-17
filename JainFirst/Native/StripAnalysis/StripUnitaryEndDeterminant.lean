module

public import JainFirst.Native.StripAnalysis.StripOrientedUnitaryEnd
public import JainFirst.Native.StripAnalysis.StripBoundaryPairSign
import all JainFirst.Native.StripAnalysis.StripBoundaryPairSign
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import TauCeti.LinearAlgebra.Matrix.DetDescent

/-! The ordered transverse determinant agrees with the sine product in oriented diagonal coordinates. -/

public noncomputable section

open Complex Matrix Matrix.UnitaryGroup TauCeti

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- With the lower frame fixed to the real coordinate plane, the ordered
intersection determinant is the determinant of the imaginary upper frame. -/
theorem det_stripBoundaryPairMatrix_one_left (A : Matrix ι ι ℂ) :
    (stripBoundaryPairMatrix 1 A).det = (A.map Complex.im).det := by
  have hr : ((1 : Matrix ι ι ℂ).map Complex.re) = 1 :=
    Matrix.map_one _ Complex.zero_re Complex.one_re
  have hi : ((1 : Matrix ι ι ℂ).map Complex.im) = 0 := by
    ext i j
    simp only [Matrix.map_apply, Matrix.one_apply, Matrix.zero_apply]
    split_ifs <;> rfl
  unfold stripBoundaryPairMatrix
  rw [hr, hi, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul]

/-- Both orientation-preserving real frame changes drop out of the exact determinant.
Only the sine entries of the actual diagonal end remain. -/
theorem det_imaginary_of_oriented_stripUnitaryEnd
    (U : unitaryGroup ι ℂ) (L R : unitaryGroup ι ℝ) (q : ι → ℝ)
    (hL : (L : Matrix ι ι ℝ).det = 1) (hR : (R : Matrix ι ι ℝ).det = 1)
    (hU : U = stripOrthogonalComplexification L * unitaryTorusHom ι (fun i ↦ Circle.exp (-q i)) *
      stripOrthogonalComplexification R) :
    ((U : Matrix ι ι ℂ).map Complex.im).det = ∏ i, -Real.sin (q i) := by
  let D : Matrix ι ι ℂ := diagonal fun i ↦ scalarStripAngleVector (q i)
  have hD : (unitaryTorusHom ι (fun i ↦ Circle.exp (-q i)) : Matrix ι ι ℂ) = D := by
    rw [coe_unitaryTorusHom]
    rfl
  have hM : (U : Matrix ι ι ℂ) =
      (L : Matrix ι ι ℝ).map ((↑) : ℝ → ℂ) * D * (R : Matrix ι ι ℝ).map ((↑) : ℝ → ℂ) := by
    rw [hU, UnitaryGroup.mul_val, UnitaryGroup.mul_val, hD,
      stripOrthogonalComplexification_matrix, stripOrthogonalComplexification_matrix]
  have hIm : (U : Matrix ι ι ℂ).map Complex.im = (L : Matrix ι ι ℝ) * D.map Complex.im * R := by
    rw [hM, Matrix.mul_assoc]
    change
      (((L : Matrix ι ι ℝ).map (algebraMap ℝ ℂ)) *
        (D * (R : Matrix ι ι ℝ).map (algebraMap ℝ ℂ))).map Complex.imLm =
      (L : Matrix ι ι ℝ) * D.map Complex.imLm * R
    rw [Matrix.map_algebraMap_mul Complex.imLm, Matrix.map_mul_algebraMap Complex.imLm, Matrix.mul_assoc]
  rw [hIm, Matrix.det_mul, Matrix.det_mul, hL, hR, one_mul, mul_one,
    ← det_stripBoundaryPairMatrix_one_left D]
  exact det_stripBoundaryPairMatrix_diagonal q

omit [DecidableEq ι] in
/-- The two end sine products have the same joint sign as the two oriented
imaginary determinants. Each determinant uses the same ordering convention. -/
theorem stripUnitaryEnd_oriented_product_pos_iff
    (l r : ι → ℝ) :
    (0 < (∏ i, -Real.sin (l i)) * (∏ i, -Real.sin (r i))) ↔
      0 < (∏ i, Real.sin (l i)) * (∏ i, Real.sin (r i)) := by
  simp only [Finset.prod_neg]
  have h : ((-1 : ℝ) ^ (Finset.univ : Finset ι).card) *
      ((-1 : ℝ) ^ (Finset.univ : Finset ι).card) = 1 := by rw [← mul_pow, neg_mul_neg, one_mul, one_pow]
  rw [mul_mul_mul_comm, h, one_mul]

end JainFirst.Native.StripAnalysis

