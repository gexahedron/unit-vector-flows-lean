module

public import JainFirst.Native.StripAnalysis.StripScalarAngleFredholm
public import TauCeti.LinearAlgebra.Matrix.Realify
import all TauCeti.LinearAlgebra.Matrix.Realify

/-!
# The oriented determinant of the two boundary frames

Complex frame changes have positive real determinant. In diagonal coordinates the
boundary determinant is exactly the product of the imaginary parts of the upper phases.
-/

public noncomputable section

open Complex Matrix
open scoped BigOperators

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Write the lower real columns first and the upper real columns second,
in the real-then-imaginary coordinates of one fixed complex fibre. -/
def stripBoundaryPairMatrix (A B : Matrix ι ι ℂ) : Matrix (ι ⊕ ι) (ι ⊕ ι) ℝ :=
  fromBlocks (A.map Complex.re) (B.map Complex.re) (A.map Complex.im) (B.map Complex.im)

omit [DecidableEq ι] in
theorem stripBoundaryPairMatrix_mul (M A B : Matrix ι ι ℂ) :
    stripBoundaryPairMatrix (M * A) (M * B) = M.realify * stripBoundaryPairMatrix A B := by
  have hLeft (A B : Matrix ι ι ℂ) (i : ι ⊕ ι) (j : ι) :
      stripBoundaryPairMatrix A B i (Sum.inl j) = A.realify i (Sum.inl j) := by
    cases i <;> simp [stripBoundaryPairMatrix]
  have hRight (A B : Matrix ι ι ℂ) (i : ι ⊕ ι) (j : ι) :
      stripBoundaryPairMatrix A B i (Sum.inr j) = B.realify i (Sum.inl j) := by
    cases i <;> simp [stripBoundaryPairMatrix]
  ext i j
  cases j with
  | inl j =>
    rw [hLeft, realify_mul]
    simp only [Matrix.mul_apply, hLeft]
  | inr j =>
    rw [hRight, realify_mul]
    simp only [Matrix.mul_apply, hRight]

/-- Applying one complex frame to both real boundary families preserves the
sign of their ordered intersection determinant. -/
theorem det_stripBoundaryPairMatrix_mul (M A B : Matrix ι ι ℂ) :
    (stripBoundaryPairMatrix (M * A) (M * B)).det =
      Complex.normSq M.det * (stripBoundaryPairMatrix A B).det := by
  rw [stripBoundaryPairMatrix_mul, Matrix.det_mul, Matrix.det_realify_complex]

/-- In the diagonal model the transverse intersection determinant is the product
of the imaginary parts of the actual top phases. -/
theorem det_stripBoundaryPairMatrix_diagonal (q : ι → ℝ) :
    (stripBoundaryPairMatrix 1 (diagonal fun i ↦ scalarStripAngleVector (q i))).det =
      ∏ i, -Real.sin (q i) := by
  have h₀ : ((1 : Matrix ι ι ℂ).map Complex.re) = 1 := by
    ext i j
    by_cases h : i = j <;> simp [Matrix.one_apply, h]
  have h₁ : ((1 : Matrix ι ι ℂ).map Complex.im) = 0 := by
    ext i j
    by_cases h : i = j <;> simp [h]
  have hD : (diagonal fun i ↦ scalarStripAngleVector (q i)).map Complex.im =
      diagonal fun i ↦ -Real.sin (q i) := by
    ext i j
    by_cases hij : i = j
    · subst j
      simp only [Matrix.map_apply, Matrix.diagonal_apply_eq]
      change (Complex.exp (((-q i : ℝ) : ℂ) * Complex.I)).im = -Real.sin (q i)
      rw [Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    · simp [diagonal_apply_ne _ hij]
  unfold stripBoundaryPairMatrix
  rw [h₀, h₁, hD, Matrix.det_fromBlocks_zero₂₁, Matrix.det_one, one_mul, Matrix.det_diagonal]

end JainFirst.Native.StripAnalysis

