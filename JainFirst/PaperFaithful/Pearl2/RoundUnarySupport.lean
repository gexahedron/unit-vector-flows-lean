module

public import JainFirst.PaperFaithful.Pearl2.RoundUnaryFamily
import all JainFirst.PaperFaithful.Pearl2.RoundUnaryFamily
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryStrings

/-! The exact support restrictions of the actual positive round unary family. -/

public noncomputable section

open CategoryTheory TauCeti
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl2.RoundUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

/-- Only the three consecutive descending labels and the top-to-minimum
label can have actual positive expected-dimension-zero unary strings. -/
theorem rigidFibre_support {i z : Fin 4} (a : RigidFibre i z) :
    (trineRelativeMaslov a.2.val.relClass = 2 ∧ i.val = z.val + 1 ∧ a.1 = 0) ∨
    (trineRelativeMaslov a.2.val.relClass = 4 ∧ i = 3 ∧ z = 0 ∧ a.1 ≤ 1) := by
  have hlength := a.2.val.two_mul_length_le_maslov
  have hpositive := a.2.val.two_le_maslov
  have hdim := a.2.property
  rw [String.expectedDimension_eq] at hdim
  obtain ⟨k, hk⟩ := trineRelativeMaslov_even a.2.val.relClass
  change trineRelativeMaslov a.2.val.relClass = k + k at hk
  have hi : (i.val : ℤ) ≤ 3 := by exact_mod_cast Nat.le_of_lt_succ i.isLt
  have hz : 0 ≤ (z.val : ℤ) := Int.natCast_nonneg _
  have hd : (z.val : ℤ) + (k + k) - (i.val : ℤ) - 1 = 0 := by
    rw [← hk]
    exact hdim
  have hp : 2 ≤ k + k := le_trans hpositive (le_of_eq hk)
  have hlo : 1 ≤ k := by linarith only [hp]
  have hhi : k ≤ 2 := by linarith only [hi, hz, hd]
  have hcases : k = 1 ∨ k = 2 := by interval_cases k <;> decide
  rcases hcases with h | h
  · have hμ : trineRelativeMaslov a.2.val.relClass = 2 := by simpa [h] using hk
    rw [hμ] at hdim
    have hij : (i.val : ℤ) = (z.val : ℤ) + 1 := by linarith only [hdim]
    exact Or.inl ⟨hμ, by exact_mod_cast hij, a.2.val.internal_count_eq_zero hμ⟩
  · have hμ : trineRelativeMaslov a.2.val.relClass = 4 := by simpa [h] using hk
    rw [hμ] at hlength hdim
    have hz0 : (z.val : ℤ) = 0 := by linarith only [hi, hz, hdim]
    have hi3 : (i.val : ℤ) = 3 := by linarith only [hz0, hdim]
    have hz0' : z.val = 0 := Int.ofNat_injective hz0
    exact Or.inr ⟨hμ, Fin.ext (by exact_mod_cast hi3), Fin.ext hz0', by omega⟩

/-- If the top-to-minimum positive unary object has two discs, each
actual component is Maslov two. -/
theorem two_disc_rigid_components (a : RoundUnary.String 3 0 1)
    (ha : a.expectedDimension = 0) (j : Fin 2) :
    trineRelativeMaslov (a.disc j).relClass = 2 := by
  have ht := (rigidFibre_support (⟨1, a, ha⟩ : RigidFibre 3 0)).resolve_left
    (fun h ↦ (by decide : (3 : ℕ) ≠ 0 + 1) h.2.1)
  have hm : trineRelativeMaslov a.relClass = 4 := ht.1
  change trineRelativeMaslov (∑ k : Fin 2, (a.disc k).relClass) = 4 at hm
  rw [map_sum, Fin.sum_univ_two] at hm
  have h0 := FirstUnaryStrings.MarkedOrbit.two_le_maslov (a.disc 0)
  have h1 := FirstUnaryStrings.MarkedOrbit.two_le_maslov (a.disc 1)
  have hj : j = 0 ∨ j = 1 := by omega
  rcases hj with rfl | rfl <;> linarith only [hm, h0, h1]

end JainFirst.PaperFaithful.Pearl2.RoundUnary
