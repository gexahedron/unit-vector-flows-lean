module

public import Mathlib.LinearAlgebra.Matrix.SesquilinearForm
public import Mathlib.LinearAlgebra.Determinant
public import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
public import Mathlib.LinearAlgebra.QuadraticForm.Radical
public import TauCeti.LinearAlgebra.QuadraticForm.Real

/-!
# The sign of a Gram determinant is `(-1)^(negative index)`

Hessian bridge of the nodes `edge-tuple-parity` and `minimum-parity` (manuscript
`paper/v2_simplified_main/torus_generation_route.tex`, revision 6, §4.3, Lemma `lem:edge`:
*the local graph-of-a-Hessian index computation gives their Morse parities*). The pairing matrix of
the brane with the graph of `ε df` at a critical point is `ε` times the Gram matrix of the Hessian
in a basis of the brane tangent space; its sign is the parity of the Morse index by Sylvester's law
of inertia (Tau Ceti `QuadraticMap.equivalent_weightedSumSquares_ite_lt_sigNeg`).

* `det_toMatrix₂_eq_sq_mul`: change of basis multiplies a Gram determinant by a nonzero square.
* `det_toMatrix₂_pos_iff_even_sigNeg`: for a symmetric bilinear form without kernel on a
  finite-dimensional real space, the Gram determinant in any basis is positive iff the negative
  index `sigNeg` of the associated quadratic form is even.
-/

public noncomputable section

open Matrix Module QuadraticMap

namespace JainFirst.Unconditional.ProductModel.Parity

set_option autoImplicit false

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- **Change of basis in a Gram determinant.** In two bases of the same space the Gram
determinants of a bilinear form differ by a nonzero square factor. -/
theorem det_toMatrix₂_eq_sq_mul {ι κ : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ]
    [DecidableEq κ] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (b : Basis ι ℝ V) (c : Basis κ ℝ V) :
    ∃ r : ℝ, r ≠ 0 ∧
      (LinearMap.toMatrix₂ b b B).det = r ^ 2 * (LinearMap.toMatrix₂ c c B).det := by
  let e : κ ≃ ι := c.indexEquiv b
  let c' : Basis ι ℝ V := c.reindex e
  have hc' : LinearMap.toMatrix₂ c' c' B = (LinearMap.toMatrix₂ c c B).submatrix e.symm e.symm := by
    ext i j
    simp [c', LinearMap.toMatrix₂_apply, Basis.reindex_apply]
  have hdet : (LinearMap.toMatrix₂ c' c' B).det = (LinearMap.toMatrix₂ c c B).det := by
    rw [hc', Matrix.det_submatrix_equiv_self]
  have hm := LinearMap.toMatrix₂_mul_basis_toMatrix (b₁ := c') (b₂ := c') b b B
  refine ⟨(c'.toMatrix b).det, ?_, ?_⟩
  · rw [← Basis.det_apply]
    exact (c'.isUnit_det b).ne_zero
  · rw [← hm, Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdet]
    ring

/-- A symmetric bilinear form with trivial kernel has a nondegenerate quadratic form. -/
theorem nondegenerate_toQuadraticMap [FiniteDimensional ℝ V] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ)
    (hsymm : ∀ x y, B x y = B y x) (hsep : ∀ x, (∀ y, B x y = 0) → x = 0) :
    (LinearMap.BilinMap.toQuadraticMap B).Nondegenerate := by
  have hker : (LinearMap.BilinMap.toQuadraticMap B).polarBilin.ker = ⊥ := by
    rw [eq_bot_iff]
    intro x hx
    rw [LinearMap.mem_ker] at hx
    refine (Submodule.mem_bot ℝ).2 (hsep x fun y ↦ ?_)
    have h := LinearMap.congr_fun hx y
    simp only [QuadraticMap.polarBilin_apply_apply, QuadraticMap.polar,
      LinearMap.BilinMap.toQuadraticMap_apply, map_add, LinearMap.add_apply,
      LinearMap.zero_apply] at h
    rw [hsymm y x] at h
    linarith
  refine ⟨?_, ?_⟩
  · rw [QuadraticMap.radical_eq_ker_polarBilin, hker]
  · rw [hker]
    simp

/-- **Sylvester's law for the Gram determinant.** For a symmetric bilinear form `B` without
kernel on a finite-dimensional real space, the Gram determinant in any basis is positive exactly
when the negative index of inertia of `x ↦ B x x` is even. -/
theorem det_toMatrix₂_pos_iff_even_sigNeg [FiniteDimensional ℝ V] {ι : Type*} [Fintype ι]
    [DecidableEq ι] (B : V →ₗ[ℝ] V →ₗ[ℝ] ℝ) (hsymm : ∀ x y, B x y = B y x)
    (hsep : ∀ x, (∀ y, B x y = 0) → x = 0) (b : Basis ι ℝ V) :
    0 < (LinearMap.toMatrix₂ b b B).det ↔ Even (sigNeg (LinearMap.BilinMap.toQuadraticMap B)) := by
  set Q := LinearMap.BilinMap.toQuadraticMap B with hQdef
  set n := finrank ℝ V
  set q := sigNeg Q
  set w : Fin n → ℝ := fun i ↦ if i.val < q then (-1 : ℝ) else 1 with hw
  obtain ⟨e⟩ := QuadraticForm.equivalent_weightedSumSquares_ite_lt_sigNeg Q
    (nondegenerate_toQuadraticMap B hsymm hsep)
  -- The diagonalizing basis.
  let c : Basis (Fin n) ℝ V := (Pi.basisFun ℝ (Fin n)).map e.toLinearEquiv.symm
  have hQe : ∀ z : Fin n → ℝ, Q (e.toLinearEquiv.symm z) = weightedSumSquares ℝ w z := by
    intro z
    have h := e.map_app (e.toLinearEquiv.symm z)
    rw [← h]
    congr 1
    exact e.toLinearEquiv.apply_symm_apply z
  have hpol : ∀ x y, 2 * B x y = Q (x + y) - Q x - Q y := by
    intro x y
    simp only [hQdef, LinearMap.BilinMap.toQuadraticMap_apply, map_add, LinearMap.add_apply]
    rw [hsymm y x]
    ring
  have hdiag : LinearMap.toMatrix₂ c c B = Matrix.diagonal w := by
    ext i j
    rw [LinearMap.toMatrix₂_apply]
    have h2 := hpol (c i) (c j)
    simp only [c, Basis.map_apply, Pi.basisFun_apply] at h2 ⊢
    rw [← map_add, hQe, hQe, hQe] at h2
    simp only [weightedSumSquares_apply, smul_eq_mul, Pi.add_apply, Pi.single_apply] at h2
    by_cases hij : i = j
    · subst hij
      simp only [Matrix.diagonal_apply_eq] at h2 ⊢
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)] at h2
      rw [Finset.sum_eq_single i (fun k _ hk ↦ by simp [hk]) (by simp)] at h2
      simp only [↓reduceIte] at h2
      linarith
    · rw [Matrix.diagonal_apply_ne _ hij]
      have hs : ∑ k, w k * (((if k = i then 1 else 0) + (if k = j then 1 else 0)) *
          ((if k = i then 1 else 0) + (if k = j then 1 else 0))) =
          ∑ k, w k * ((if k = i then 1 else 0) * (if k = i then 1 else 0)) +
            ∑ k, w k * ((if k = j then 1 else 0) * (if k = j then 1 else 0)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun k _ ↦ ?_
        by_cases hki : k = i
        · subst hki
          simp [hij]
        · by_cases hkj : k = j
          · subst hkj
            simp [hki]
          · simp [hki, hkj]
      rw [hs] at h2
      linarith
  have hprod : (Matrix.diagonal w).det = (-1) ^ q := by
    rw [Matrix.det_diagonal, hw, Finset.prod_ite, Finset.prod_const_one, mul_one,
      Finset.prod_const]
    congr 1
    rw [Fin.card_filter_val_lt]
    have h := sigPos_le_finrank (Q := -Q)
    rw [sigPos_neg] at h
    exact min_eq_right h
  obtain ⟨r, hr, hdet⟩ := det_toMatrix₂_eq_sq_mul B b c
  rw [hdet, hdiag, hprod]
  have hr2 : 0 < r ^ 2 := by positivity
  constructor
  · intro h
    by_contra hodd
    rw [Nat.not_even_iff_odd] at hodd
    rw [hodd.neg_one_pow] at h
    nlinarith
  · intro h
    rw [h.neg_one_pow, mul_one]
    exact hr2

end JainFirst.Unconditional.ProductModel.Parity
