module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Sharp tree-degree arithmetic: if there are only two possible leaves,
there are no trivalent ghosts. The two exceptional vertices are fixed by
the actual geometry and do not involve a choice of enumeration root. -/

public section

open scoped BigOperators

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

set_option autoImplicit false
set_option Elab.async false

/-- A genuine tree with only two possible leaves must have exactly these two
leaves, and degree two at every other vertex. -/
theorem degree_eq_one_at_both_possible_leaves
    {V : Type*} [Fintype V] (deg : V → ℕ) {a b : V} (hab : a ≠ b)
    (hAll : ∀ v, 0 < deg v)
    (hElse : ∀ v, v ≠ a → v ≠ b → 2 ≤ deg v)
    (hTree : (∑ v, deg v) + 2 = Fintype.card V * 2) :
    deg a = 1 ∧ deg b = 1 ∧ ∀ v, v ≠ a → v ≠ b → deg v = 2 := by
  classical
  let rest := ((Finset.univ : Finset V).erase a).erase b
  have hb₁ : b ∈ (Finset.univ : Finset V).erase a :=
    Finset.mem_erase.2 ⟨hab.symm,Finset.mem_univ _⟩
  have ha₁ : a ∈ (Finset.univ : Finset V) := Finset.mem_univ _
  have hSplit : (∑ v ∈ rest, deg v) + deg b + deg a = ∑ v, deg v := by
    dsimp only [rest]
    rw [Finset.sum_erase_add _ _ hb₁,Finset.sum_erase_add _ _ ha₁]
  have hRest (v : V) (hv : v ∈ rest) : 2 ≤ deg v := by
    obtain ⟨hneB,hv'⟩ := Finset.mem_erase.1 hv
    exact hElse v (Finset.mem_erase.1 hv').1 hneB
  have hC1 := Finset.card_erase_add_one hb₁
  have hC2 := Finset.card_erase_add_one ha₁
  have hC : rest.card + 2 = Fintype.card V := by
    change rest.card + 1 = ((Finset.univ : Finset V).erase a).card at hC1
    change (rest.card + 1) + 1 = Fintype.card V
    rw [hC1]
    simpa only [Finset.card_univ] using hC2
  have hLo : rest.card * 2 ≤ ∑ v ∈ rest, deg v := by
    calc
      rest.card * 2 = ∑ _v ∈ rest, (2 : ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum hRest
  have hA := hAll a
  have hB := hAll b
  have hAEq : deg a = 1 := by omega
  have hBEq : deg b = 1 := by omega
  refine ⟨hAEq,hBEq,fun v hva hvb ↦ ?_⟩
  have hvRest : v ∈ rest := Finset.mem_erase.2
    ⟨hvb,Finset.mem_erase.2 ⟨hva,Finset.mem_univ _⟩⟩
  by_contra hv
  have hLt : (∑ _v ∈ rest, (2:ℕ)) < ∑ v ∈ rest, deg v :=
    Finset.sum_lt_sum hRest ⟨v,hvRest,lt_of_le_of_ne (hRest v hvRest) (Ne.symm hv)⟩
  have hConst : (∑ _v ∈ rest, (2:ℕ)) = rest.card * 2 := by simp
  rw [hConst] at hLt
  omega

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.degree_eq_one_at_both_possible_leaves' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.degree_eq_one_at_both_possible_leaves
