module

public import Mathlib.Tactic

@[expose] public section

/-!
# Finite algebra for the native trine-coordinate proof

This file checks only the algebra used with the repository's existing relative
intersection homomorphisms.  It does not redefine or assume an analytic disc
index, and it does not claim that the native geometric attachment has been built.
-/

namespace JainFirst.Simplification12

section Weights

variable {K : Type*} [Field K]

/-- The two weights meeting a factor sphere have its prescribed square weight. -/
theorem trine_sphere_weight (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (b / (c * a)) * (c / (a * b)) = a⁻¹ ^ 2 := by
  field_simp

/-- The simultaneous hemisphere filling has the same torus and trine weight. -/
theorem trine_circle_weight (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / (b * c)) * (b / (c * a)) * (c / (a * b)) = a⁻¹ * b⁻¹ * c⁻¹ := by
  field_simp

/-- The potential is one common count times this explicit rational expression. -/
theorem trine_sum_weights (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    a / (b * c) + b / (c * a) + c / (a * b) =
      (a ^ 2 + b ^ 2 + c ^ 2) / (a * b * c) := by
  field_simp

/-- Conservation kills the potential over the original characteristic-two field. -/
theorem trine_sum_weights_zero [CharP K 2]
    (a b c : K) (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0)
    (hflow : a + b + c = 0) :
    a / (b * c) + b / (c * a) + c / (a * b) = 0 := by
  rw [trine_sum_weights a b c ha hb hc]
  have htwo : (2 : K) = 0 := CharP.cast_eq_zero K 2
  have hsq : a ^ 2 + b ^ 2 + c ^ 2 = (a + b + c) ^ 2 := by
    simp only [add_sq, htwo, zero_mul, add_zero]
  rw [hsq, hflow, zero_pow (by decide : 2 ≠ 0), zero_div]

end Weights

section DoubleLift

variable {A B : Type*} [AddCommGroup A] [AddCommGroup B]

/-- An involution's sign on lifted sphere classes determines every integral
intersection coordinate; torsion in the relative group needs no cancellation. -/
theorem coordinate_negation_from_double_lifts
    (j : A →+ B) (rho : B →+ B) (I : B →+ ℤ)
    (lift : ∀ b : B, ∃ a : A, j a = (2 : ℕ) • b)
    (hsphere : ∀ a : A, rho (j a) = -(j a)) (b : B) :
    I (rho b) = -(I b) := by
  obtain ⟨a, ha⟩ := lift b
  have h : (2 : ℕ) • rho b = -((2 : ℕ) • b) := by
    calc
      (2 : ℕ) • rho b = rho ((2 : ℕ) • b) := (map_nsmul rho 2 b).symm
      _ = rho (j a) := by rw [ha]
      _ = -(j a) := hsphere a
      _ = -((2 : ℕ) • b) := by rw [ha]
  have hi := congrArg I h
  simp only [map_nsmul, map_neg, nsmul_eq_mul] at hi
  omega

/-- Periods follow from a doubled sphere lift and its sphere normalizations. -/
theorem periods_from_double_lift
    (intersectionSum sphereSum maslov : ℤ) (area : ℝ)
    (hI : 2 * intersectionSum = 2 * sphereSum)
    (hM : 2 * maslov = 4 * sphereSum)
    (hA : 2 * area = 4 * Real.pi * (sphereSum : ℝ)) :
    maslov = 2 * intersectionSum ∧ area = Real.pi * (maslov : ℝ) := by
  have hsum : intersectionSum = sphereSum := by omega
  have hm : maslov = 2 * sphereSum := by omega
  constructor
  · omega
  · rw [hm]
    push_cast
    nlinarith

/-- Cyclic symmetry of the common-circle filling gives its three coordinates. -/
theorem common_circle_coordinates (a b c : ℤ)
    (hab : a = b) (hbc : b = c) (hmaslov : 2 * (a + b + c) = 6) :
    a = 1 ∧ b = 1 ∧ c = 1 := by
  omega

end DoubleLift

end JainFirst.Simplification12
