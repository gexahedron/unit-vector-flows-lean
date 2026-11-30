module

public import JainFirst.Native.StripAnalysis.StripFrameDeterminantComparison
public import Mathlib.LinearAlgebra.Orientation

/-! The sign of the ordered pairing determinant is independent of the particular positive bases and simultaneous indexing. -/

public noncomputable section

open Function Matrix Module Set TauCeti

namespace JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

variable {E₀ E₁ V ι ι' : Type*}
  [AddCommGroup E₀] [Module ℝ E₀] [AddCommGroup E₁] [Module ℝ E₁] [AddCommGroup V] [Module ℝ V]
  [Fintype ι] [DecidableEq ι] [Fintype ι'] [DecidableEq ι']

private theorem basisChange_det_pos {E : Type*} [AddCommGroup E] [Module ℝ E]
    (β γ : Basis ι' ℝ E) (h : β.orientation = γ.orientation) :
    0 < LinearMap.det (γ.equivFun.symm.trans β.equivFun).toLinearMap := by
  have hPos := (β.orientation_eq_iff_det_pos γ).mp h
  rw [β.det_apply] at hPos
  rw [← LinearMap.det_toMatrix']
  convert hPos using 2
  ext i j
  rw [LinearMap.toMatrix'_apply, Basis.toMatrix_apply]
  change β.equivFun (γ.equivFun.symm (Pi.single j 1)) i = _
  rw [Basis.equivFun_symm_single]
  rfl

/-- Replacing either brane basis by another positive basis multiplies the
ordered symplectic intersection determinant by a positive scalar. -/
theorem exists_pos_mul_det_symplecticBoundaryPairingMatrix_of_orientedBases
    (ω : SymplecticForm V) (j₀ : E₀ →ₗ[ℝ] V) (j₁ : E₁ →ₗ[ℝ] V)
    (r : ι' ≃ ι) (β₀ : Basis ι ℝ E₀) (β₁ : Basis ι ℝ E₁)
    (γ₀ : Basis ι' ℝ E₀) (γ₁ : Basis ι' ℝ E₁)
    (h₀ : (β₀.reindex r.symm).orientation = γ₀.orientation)
    (h₁ : (β₁.reindex r.symm).orientation = γ₁.orientation) :
    ∃ a > (0 : ℝ),
      (symplecticBoundaryPairingMatrix ω (j₀ ∘ₗ γ₀.equivFun.symm.toLinearMap)
        (j₁ ∘ₗ γ₁.equivFun.symm.toLinearMap)).det =
      a * (symplecticBoundaryPairingMatrix ω (j₀ ∘ₗ β₀.equivFun.symm.toLinearMap)
        (j₁ ∘ₗ β₁.equivFun.symm.toLinearMap)).det := by
  let A₀ := j₀ ∘ₗ (β₀.reindex r.symm).equivFun.symm.toLinearMap
  let A₁ := j₁ ∘ₗ (β₁.reindex r.symm).equivFun.symm.toLinearMap
  let T₀ := γ₀.equivFun.symm.trans (β₀.reindex r.symm).equivFun
  let T₁ := γ₁.equivFun.symm.trans (β₁.reindex r.symm).equivFun
  have hA₀ : j₀ ∘ₗ γ₀.equivFun.symm.toLinearMap = A₀ ∘ₗ T₀.toLinearMap := by
    apply LinearMap.ext
    intro v
    change j₀ (γ₀.equivFun.symm v) = j₀ ((β₀.reindex r.symm).equivFun.symm ((β₀.reindex r.symm).equivFun (γ₀.equivFun.symm v)))
    rw [LinearEquiv.symm_apply_apply]
  have hA₁ : j₁ ∘ₗ γ₁.equivFun.symm.toLinearMap = A₁ ∘ₗ T₁.toLinearMap := by
    apply LinearMap.ext
    intro v
    change j₁ (γ₁.equivFun.symm v) = j₁ ((β₁.reindex r.symm).equivFun.symm ((β₁.reindex r.symm).equivFun (γ₁.equivFun.symm v)))
    rw [LinearEquiv.symm_apply_apply]
  let M := symplecticBoundaryPairingMatrix ω (j₀ ∘ₗ β₀.equivFun.symm.toLinearMap)
    (j₁ ∘ₗ β₁.equivFun.symm.toLinearMap)
  have hM : symplecticBoundaryPairingMatrix ω A₀ A₁ = M.submatrix r r := by
    ext i j
    simp only [symplecticBoundaryPairingMatrix, M, A₀, A₁, Matrix.submatrix_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, Basis.equivFun_symm_single, Basis.reindex_apply, Equiv.symm_symm]
  refine ⟨LinearMap.det T₀.toLinearMap * LinearMap.det T₁.toLinearMap,
    mul_pos (basisChange_det_pos _ _ h₀) (basisChange_det_pos _ _ h₁), ?_⟩
  rw [hA₀, hA₁, det_symplecticBoundaryPairingMatrix_comp, hM, Matrix.det_submatrix_equiv_self]
  change LinearMap.det T₀.toLinearMap * M.det * LinearMap.det T₁.toLinearMap = _ * M.det
  ring

end JainFirst.Native.StripAnalysis

