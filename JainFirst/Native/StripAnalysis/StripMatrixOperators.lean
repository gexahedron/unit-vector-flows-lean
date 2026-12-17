module

public import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse
public import Mathlib.Analysis.Complex.Basic
public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Pointwise complex matrices act as real bounded operators on the same product fibre. -/

public noncomputable section

open Complex Function Matrix Set
open scoped ContDiff Matrix.Norms.Elementwise

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

local notation "Vec" n => (Fin n → ℂ)
local notation "Mat" n => Matrix (Fin n) (Fin n) ℂ
local notation "MatEnd" n => ((Fin n → ℂ) →L[ℝ] (Fin n → ℂ))

/-- Literal complex matrix multiplication as a bounded real operator on the product
fibre used by the scalar diagonal strip. -/
def stripMatrixOperator {n : ℕ} : (Mat n) →L[ℝ] (MatEnd n) :=
  ({ toFun := fun M ↦ ((Matrix.toLin' M).restrictScalars ℝ).toContinuousLinearMap
     map_add' := by intro M N; ext v i; simp [map_add]
     map_smul' := by
       intro r M
       apply ContinuousLinearMap.ext
       intro v
       ext i
       change ((Matrix.toLin' (r • M)) v) i = r • ((Matrix.toLin' M) v) i
       rw [show r • M = (r : ℂ) • M from rfl, map_smul]
       rfl } : (Mat n) →ₗ[ℝ] (MatEnd n)).toContinuousLinearMap

@[simp] theorem stripMatrixOperator_apply {n : ℕ} (M : Mat n) (v : Vec n) :
    stripMatrixOperator M v = M *ᵥ v :=
  Matrix.toLin'_apply M v

@[simp] theorem stripMatrixOperator_one {n : ℕ} :
    stripMatrixOperator (1 : Mat n) = ContinuousLinearMap.id ℝ (Vec n) := by
  ext v i
  simp

theorem stripMatrixOperator_mul {n : ℕ} (M N : Mat n) :
    stripMatrixOperator (M * N) = stripMatrixOperator M ∘L stripMatrixOperator N := by
  apply ContinuousLinearMap.ext
  intro v
  change (stripMatrixOperator (M * N)) v = stripMatrixOperator M (stripMatrixOperator N v)
  simp only [stripMatrixOperator_apply]
  exact (Matrix.mulVec_mulVec v M N).symm

theorem stripMatrixOperator_complex {n : ℕ} (M : Mat n) (v : Vec n) :
    stripMatrixOperator M (Complex.I • v) = Complex.I • stripMatrixOperator M v :=
  (Matrix.toLin' M).map_smul _ _

/-- A nonzero matrix determinant gives an actual invertible continuous endomorphism. -/
theorem stripMatrixOperator_isInvertible {n : ℕ} (M : Mat n) (hM : M.det ≠ 0) :
    (stripMatrixOperator M).IsInvertible := by
  have h := isUnit_iff_ne_zero.mpr hM
  let e := Matrix.toLin'OfInv (Matrix.nonsing_inv_mul M h) (Matrix.mul_nonsing_inv M h)
  refine ⟨(e.restrictScalars ℝ).toContinuousLinearEquiv, ?_⟩
  apply ContinuousLinearMap.ext
  intro v
  rfl

/-- The inverse operator of a smooth nonsingular complex matrix field is smooth
for the real operator norm on the same finite product fibre. -/
theorem contDiff_stripMatrixOperator_inverse {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {n : ℕ} {A : X → Mat n} (hA : ContDiff ℝ ∞ A) (hInv : ∀ x, (A x).det ≠ 0) :
    ContDiff ℝ ∞ (fun x ↦ (stripMatrixOperator (A x)).inverse) := by
  rw [contDiff_iff_contDiffAt]
  intro x
  exact ((stripMatrixOperator.contDiff.comp hA).contDiffAt).clm_inverse
    (stripMatrixOperator_isInvertible (A x) (hInv x))

end JainFirst.Native.StripAnalysis

