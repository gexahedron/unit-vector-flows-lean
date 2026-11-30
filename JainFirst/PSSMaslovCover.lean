module

public import JainFirst.TrineFloerWeights
public import JainFirst.TrineMaslovValues
import all JainFirst.TrineFloerWeights

/-!
# Why the Maslov cover loses the trine character

Three invertible weights summing to zero in characteristic two cannot all be equal.
Consequently, if their classes have the same Maslov index, their character is nontrivial
on the kernel of that index. The compatible trine weights have exactly this property.
Thus the class-refined PSS comparison cannot be obtained merely by specializing BC07's
untwisted Maslov-cover complex. Class refinement must precede character specialization.
-/

public noncomputable section

open CategoryTheory
open scoped BigOperators

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.PSS

/-- Three unit weights with zero sum and equal additive index detect a nontrivial character
on the kernel of that index. -/
theorem exists_zeroIndex_nontrivial_weight {Γ K : Type*} [AddCommGroup Γ]
    [Field K] [CharP K 2] (w : Γ →+ Additive Kˣ) (index : Γ →+ ℤ) (B : Fin 3 → Γ)
    (hi : ∀ i, index (B i) = index (B 0))
    (hs : ∑ i, (Additive.toMul (w (B i)) : Kˣ).val = 0) :
    ∃ C, index C = 0 ∧ Additive.toMul (w C) ≠ 1 := by
  have hne : ∃ i, w (B i) ≠ w (B 0) := by
    by_contra! h
    simp_rw [h] at hs
    rw [Fin.sum_univ_three] at hs
    have hz : (Additive.toMul (w (B 0)) : Kˣ).val = 0 := by
      simpa only [CharTwo.add_self_eq_zero, zero_add, add_zero] using hs
    exact Units.ne_zero _ hz
  obtain ⟨i, hne⟩ := hne
  refine ⟨B i - B 0, by rw [map_sub, hi, sub_self], ?_⟩
  intro h
  have hz : w (B i - B 0) = 0 := toMul_eq_one.mp h
  rw [map_sub, sub_eq_zero] at hz
  exact hne hz

variable {K : Type} [Field K] [CharP K 2] [IsAlgClosed K] {q : Fin 3 → Kˣ}
  (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive Kˣ)) (trineSphereBackground q))
  (hq : ∑ i, ((q i : K)⁻¹) = 0)

include hq

/-- For every compatible trine brane there is a Maslov-zero class with nontrivial weight.
The corresponding area is also zero by monotonicity, but its character is not one. -/
theorem trine_exists_maslov_zero_nontrivial_weight :
    ∃ B : IntegralTrineRelativeSecondHomology,
      trineRelativeMaslov B = 0 ∧ (Additive.toMul (β.evaluate B) : Kˣ) ≠ 1 := by
  apply exists_zeroIndex_nontrivial_weight β.evaluate.toAddMonoidHom
    trineRelativeMaslov.hom.toAddMonoidHom trineDiagonalBasis
  · intro i
    exact (trineRelativeMaslov_diagonalBasis i).trans
      (trineRelativeMaslov_diagonalBasis 0).symm
  · exact trineDiscWeight_sum_eq_zero hq β

/-- The character required in Section 4 does not descend to the Maslov quotient. -/
theorem trine_character_not_factors_through_maslov :
    ¬ ∃ v : ℤ →+ Additive Kˣ,
      β.evaluate.toAddMonoidHom = v.comp trineRelativeMaslov.hom.toAddMonoidHom := by
  obtain ⟨B, hB, hw⟩ := trine_exists_maslov_zero_nontrivial_weight β hq
  rintro ⟨v, hv⟩
  have hz : β.evaluate B = 0 := by
    have h := congrArg (fun f ↦ f B) hv
    simpa only [AddMonoidHom.comp_apply, LinearMap.toAddMonoidHom_coe, hB, map_zero] using h
  exact hw (by rw [hz]; rfl)

end JainFirst.PSS
