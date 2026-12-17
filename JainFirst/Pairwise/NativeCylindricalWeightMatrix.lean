module

public import Mathlib.LinearAlgebra.Matrix.ToLin
public import Mathlib.Data.Fintype.BigOperators

/-! The sum of the actual ordered rigid-pair products is exactly the
off-diagonal entry of the square of the weighted matrix. -/

@[expose] public noncomputable section

open scoped BigOperators

namespace JainFirst.Pairwise.NativeCylindricalWeightedBoundary

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

/-- Split the actual intermediate chord through its two original
incoming fibres. Row is output and column is input, so these two sums
are exactly the two terms in the claimed off-diagonal identity. -/
theorem offDiagonal_comp_eq_zero_of_pair_sums
    {U W C K : Type*} [Fintype U] [Fintype W] [Fintype C] [CommRing K]
    (e : U ⊕ W ≃ C) (Rigid : C → C → Type*) [∀ i o, Fintype (Rigid i o)]
    (weight : ∀ {i o}, Rigid i o → K)
    (hPair : ∀ (y : U) (x : W),
      (∑ p : (Σ m : C, Rigid m (e (Sum.inl y)) × Rigid (e (Sum.inr x)) m),
        weight p.2.1 * weight p.2.2) = 0) :
    let dU : Matrix U U K := fun y x ↦ ∑ z : Rigid (e (Sum.inl x)) (e (Sum.inl y)), weight z
    let a : Matrix U W K := fun y x ↦ ∑ z : Rigid (e (Sum.inr x)) (e (Sum.inl y)), weight z
    let dW : Matrix W W K := fun y x ↦ ∑ z : Rigid (e (Sum.inr x)) (e (Sum.inr y)), weight z
    dU.mulVecLin.comp a.mulVecLin + a.mulVecLin.comp dW.mulVecLin = 0 := by
  classical
  intro dU a dW
  have hm : dU * a + a * dW = 0 := by
    ext y x
    let F (m : C) (z : Rigid m (e (Sum.inl y)) × Rigid (e (Sum.inr x)) m) :=
      weight z.1 * weight z.2
    have h : (∑ p : (Σ m : C, Rigid m (e (Sum.inl y)) × Rigid (e (Sum.inr x)) m),
        F p.1 p.2) = 0 := hPair y x
    rw [Fintype.sum_sigma' F] at h
    let c (m : C) := (∑ p : Rigid m (e (Sum.inl y)), weight p) *
      (∑ p : Rigid (e (Sum.inr x)) m, weight p)
    have hMid (m : C) : (∑ z, F m z) = c m := by
      simp only [Fintype.sum_prod_type, F, c, ← Finset.mul_sum, ← Finset.sum_mul]
    simp only [hMid] at h
    have hEq : (∑ z : U ⊕ W, c (e z)) = ∑ m : C, c m :=
      Fintype.sum_equiv e _ _ (fun _ ↦ rfl)
    change (∑ m : C, c m) = 0 at h
    rw [← hEq, Fintype.sum_sum_type] at h
    simpa only [Matrix.add_apply, Matrix.mul_apply, Matrix.zero_apply, dU, a, dW, c] using h
  rw [← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_mul, ← Matrix.mulVecLin_add,
    hm, Matrix.mulVecLin_zero]

end JainFirst.Pairwise.NativeCylindricalWeightedBoundary

/-- info: 'JainFirst.Pairwise.NativeCylindricalWeightedBoundary.offDiagonal_comp_eq_zero_of_pair_sums' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeCylindricalWeightedBoundary.offDiagonal_comp_eq_zero_of_pair_sums
