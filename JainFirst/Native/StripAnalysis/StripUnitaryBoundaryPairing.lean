module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.LinearAlgebra.UnitaryGroup
public import TauCeti.Geometry.Symplectic.AlmostComplex

/-! The end determinant is the actual symplectic pairing of the ordered boundary frames. -/

public noncomputable section

open Complex Matrix Matrix.UnitaryGroup TauCeti WithLp

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The actual Euclidean columns of the ordered unitary boundary frame. -/
@[expose] def stripUnitaryBoundaryColumn (A : unitaryGroup ι ℂ) (j : ι) : EuclideanSpace ℂ ι :=
  toLp 2 (fun i ↦ A i j)

/-- In any compatible complex Euclidean model the relative imaginary matrix is
exactly the symplectic pairing matrix of the two actual real boundary frames. -/
theorem map_imaginary_stripUnitaryRelative_eq_symplecticPairing
    (σ : SymplecticForm (EuclideanSpace ℂ ι))
    (hσ : ∀ x y, (inner ℂ x y).im = σ x y)
    (A B : unitaryGroup ι ℂ) :
    (((A⁻¹ * B : unitaryGroup ι ℂ) : Matrix ι ι ℂ)).map Complex.im =
      fun i j ↦ σ (stripUnitaryBoundaryColumn A i) (stripUnitaryBoundaryColumn B j) := by
  ext i j
  rw [← hσ]
  change (((A⁻¹ * B : unitaryGroup ι ℂ) : Matrix ι ι ℂ) i j).im =
    (inner ℂ (stripUnitaryBoundaryColumn A i) (stripUnitaryBoundaryColumn B j)).im
  rw [UnitaryGroup.mul_val, UnitaryGroup.inv_val, Matrix.star_eq_conjTranspose]
  congr 1
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, PiLp.inner_apply,
    RCLike.inner_apply', starRingEnd_apply, stripUnitaryBoundaryColumn]

end JainFirst.Native.StripAnalysis

