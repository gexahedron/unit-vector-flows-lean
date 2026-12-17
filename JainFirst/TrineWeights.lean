module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.FieldTheory.IsAlgClosed.Basic
import Mathlib.Tactic.FieldSimp

/-!
# Coefficient identities for the trine and the equator

For the trine the disc weights extend the three sphere weights and sum to zero under the
reciprocal-weight relation. For the equator the two hemisphere terms at a square-root
holonomy are equal, and their sum vanishes in characteristic two.
-/

public section

namespace JainFirst

/-- The three disc weights prescribed by the paper extend the sphere weights and sum to zero.
Each sphere weight is a product of the two disc weights in its relative homology class. -/
theorem exists_trine_weights {K : Type*} [Field K] [IsAlgClosed K] {q₁ q₂ q₃ : K}
    (h₁ : q₁ ≠ 0) (h₂ : q₂ ≠ 0) (h₃ : q₃ ≠ 0)
    (h : q₁⁻¹ + q₂⁻¹ + q₃⁻¹ = 0) :
    ∃ b₁ b₂ b₃ : K,
      b₂ * b₃ = q₁ ∧ b₃ * b₁ = q₂ ∧ b₁ * b₂ = q₃ ∧ b₁ + b₂ + b₃ = 0 := by
  obtain ⟨d, hd⟩ := IsAlgClosed.exists_pow_nat_eq (q₁ * q₂ * q₃) zero_lt_two
  refine ⟨d / q₁, d / q₂, d / q₃, ?_, ?_, ?_, ?_⟩
  · rw [div_mul_div_comm, ← pow_two, hd]
    field_simp
  · rw [div_mul_div_comm, ← pow_two, hd]
    field_simp
  · rw [div_mul_div_comm, ← pow_two, hd]
    field_simp
  · simp only [div_eq_mul_inv, ← mul_add, h, mul_zero]

/-- The one-factor torus potential is a square divided by the holonomy in characteristic two. -/
theorem equator_potential_eq {K : Type*} [Field K] [CharP K 2] {q l z : K}
    (hl : l ^ 2 = q) (hz : z ≠ 0) : z + q / z = (z - l) ^ 2 / z := by
  have htwo : (2 : K) = 0 := CharTwo.two_eq_zero
  apply (eq_div_iff hz).mpr
  rw [add_mul, div_mul_cancel₀ _ hz, sub_sq, htwo, zero_mul, zero_mul, sub_zero, hl, pow_two]

end JainFirst
