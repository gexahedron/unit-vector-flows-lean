module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryFamily

/-! Exact positive rigid support for the specified datum, in every unary slot. -/

public noncomputable section

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

set_option backward.isDefEq.respectTransparency false

theorem rigidFibre_support {i z : Fin 4} (a : RigidFibre i z) :
    (trineRelativeMaslov a.2.val.relClass = 2 ∧ i.val = z.val + 1 ∧ a.1 = 0) ∨
    (trineRelativeMaslov a.2.val.relClass = 4 ∧ i = 3 ∧ z = 0 ∧ a.1 ≤ 1) := by
  have hlen := a.2.val.two_mul_length_le_maslov
  push_cast at hlen
  have hd := a.2.val.expectedDimension_eq
  rw [a.2.property] at hd
  obtain ⟨m, hm⟩ := trineRelativeMaslov_even a.2.val.relClass
  change trineRelativeMaslov a.2.val.relClass = m + m at hm
  change 0 = (z.val : ℤ) + trineRelativeMaslov a.2.val.relClass - i.val - 1 at hd
  rw [hm] at hlen hd
  have hi : (i.val : ℤ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hz : 0 ≤ (z.val : ℤ) := Int.natCast_nonneg _
  have hn : 0 ≤ (a.1 : ℤ) := Int.natCast_nonneg _
  have hlo : 1 ≤ m := by linarith only [hlen, hn]
  have hhi : m ≤ 2 := by linarith only [hd, hi, hz]
  have h12 : m = 1 ∨ m = 2 := by interval_cases m <;> decide
  rcases h12 with rfl | rfl
  · exact Or.inl ⟨hm.trans (by norm_num), by omega, by omega⟩
  · exact Or.inr ⟨hm.trans (by norm_num), Fin.ext (by change i.val = 3; omega),
      Fin.ext (by change z.val = 0; omega), by omega⟩

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary
