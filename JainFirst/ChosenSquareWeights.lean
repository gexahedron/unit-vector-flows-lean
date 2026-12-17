module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.Ring

/-! Elementary weight identities over an arbitrary characteristic-two field.
No algebraic closure, perfection, or existence of square roots is used. -/

@[expose] public section

namespace ChosenSquareWeights

variable {K : Type*} [Field K] [CharP K 2]

omit [CharP K 2] in
theorem inverse_triple_relation (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (h : a + b + c = 0) :
    a⁻¹ * b⁻¹ + a⁻¹ * c⁻¹ + b⁻¹ * c⁻¹ = 0 := by
  field_simp
  simpa [add_comm, add_left_comm, add_assoc] using h

theorem sum_weights (a b c : K) :
    (b + c) + (a + c) + (a + b) = 0 := by
  calc
    (b + c) + (a + c) + (a + b) = (a + b + c) + (a + b + c) := by ring
    _ = 0 := CharTwo.add_self_eq_zero _

omit [CharP K 2] in
theorem product_weights (a b c : K) (h : a * b + a * c + b * c = 0) :
    (a + c) * (a + b) = a ^ 2 := by
  calc
    (a + c) * (a + b) = a ^ 2 + (a * b + a * c + b * c) := by ring
    _ = a ^ 2 := by rw [h, add_zero]

theorem weight_eq_quotient (a b c : K) (ha : a ≠ 0)
    (h : a * b + a * c + b * c = 0) :
    b + c = b * c / a := by
  apply (eq_div_iff ha).2
  have hm : a * (b + c) + b * c = 0 := by simpa [mul_add] using h
  have : a * (b + c) = b * c := by
    simpa only [CharTwo.neg_eq] using eq_neg_of_add_eq_zero_left hm
  simpa only [mul_comm] using this

theorem weight_ne_zero (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0)
    (hc : c ≠ 0) (h : a * b + a * c + b * c = 0) : b + c ≠ 0 := by
  rw [weight_eq_quotient a b c ha h]
  exact div_ne_zero (mul_ne_zero hb hc) ha

end ChosenSquareWeights
