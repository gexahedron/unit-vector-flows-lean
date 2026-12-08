module

public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! The sharp unary end budget tolerates zero-ended bubble vertices.

The graph already has a strict-order parent for each vertex other than zero.
Breaking edges have two positive-ended vertices. No restriction is imposed on
the combinatorial root: the minimum positive-ended vertex supplies the one
missing child, regardless of where the original building listed its bubbles. -/

public section

open Set
open scoped BigOperators

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1500000

/-- A literal unary building with no one-ended main has exactly two ends
on each positive-ended vertex. Exactly one of these vertices is not a
breaking child, without any assumption on the full building's root. -/
theorem unary_budget_positive_ends_and_first
    {n : ℕ} (len : Fin (n+1) → ℕ) (parent : Fin n → Fin (n+1))
    (Break : Finset (Fin n))
    (hOrder : ∀ e, parent e < e.succ)
    (hSpan : ∀ e ∈ Break, 0 < len (parent e) ∧ 0 < len e.succ)
    (hNonempty : ∃ v, 0 < len v)
    (hNoOne : ∀ v, 0 < len v → 2 ≤ len v)
    (hBudget : (∑ v, len v) ≤ 2 + Break.card * 2) :
    (∀ v, len v = 0 ∨ len v = 2) ∧
      ∃ first : Fin (n+1), 0 < len first ∧
        (∀ v, 0 < len v → first ≤ v) ∧
        Break.image Fin.succ = (Finset.univ.filter (fun v ↦ 0 < len v)).erase first := by
  classical
  let main : Finset (Fin (n+1)) := Finset.univ.filter (fun v ↦ 0 < len v)
  let children := Break.image Fin.succ
  have hMain (v : Fin (n+1)) : v ∈ main ↔ 0 < len v := by simp [main]
  obtain ⟨v,hv⟩ := hNonempty
  have hNE : main.Nonempty := ⟨v,(hMain v).2 hv⟩
  let r := main.min' hNE
  have hr : r ∈ main := Finset.min'_mem main hNE
  have hSub : children ⊆ main := by
    intro v hv
    obtain ⟨e,he,rfl⟩ := Finset.mem_image.1 hv
    exact (hMain _).2 (hSpan e he).2
  have hrNot : r ∉ children := by
    intro h
    obtain ⟨e,he,hEq⟩ := Finset.mem_image.1 h
    have hmin : r ≤ parent e := Finset.min'_le main _ ((hMain _).2 (hSpan e he).1)
    exact (not_lt_of_ge hmin) (hEq ▸ hOrder e)
  have hErase : children ⊆ main.erase r :=
    fun v hv ↦ Finset.mem_erase.2 ⟨fun heq ↦ hrNot (heq ▸ hv),hSub hv⟩
  have hChildCard : children.card = Break.card :=
    Finset.card_image_of_injective Break (Fin.succ_injective n)
  have hCount := Finset.card_le_card hErase
  rw [hChildCard,Finset.card_erase_of_mem hr] at hCount
  have hAtLeast : 0 < main.card := Finset.card_pos.mpr hNE
  let baseline (v : Fin (n+1)) : ℕ := if 0 < len v then 2 else 0
  have hPoint (v : Fin (n+1)) : baseline v ≤ len v := by
    unfold baseline
    split
    · exact hNoOne v (by assumption)
    · exact Nat.zero_le _
  have hBaseline : (∑ v, baseline v) = main.card * 2 := by
    calc
      (∑ v, baseline v) = ∑ _v ∈ main, (2 : ℕ) := by
        simp only [main,baseline,Finset.sum_filter]
      _ = main.card * 2 := by simp
  have hLow : main.card * 2 ≤ ∑ v, len v := hBaseline ▸ Finset.sum_le_sum (fun v _ ↦ hPoint v)
  have hExactCount : main.card = Break.card + 1 := by omega
  have hEqual (v : Fin (n+1)) : len v = baseline v := by
    by_contra h
    have hLt : baseline v < len v := lt_of_le_of_ne (hPoint v) (Ne.symm h)
    have hSum : (∑ v, baseline v) < ∑ v, len v :=
      Finset.sum_lt_sum (fun v _ ↦ hPoint v) ⟨v,Finset.mem_univ _,hLt⟩
    rw [hBaseline] at hSum
    omega
  refine ⟨fun v ↦ ?_,r,(hMain _).1 hr,
    fun v hv ↦ Finset.min'_le main _ ((hMain v).2 hv),?_⟩
  · rw [hEqual v]
    unfold baseline
    split <;> simp
  · apply Finset.eq_of_subset_of_card_le hErase
    rw [hChildCard,Finset.card_erase_of_mem hr,hExactCount]
    exact Nat.le_refl _

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.unary_budget_positive_ends_and_first' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.unary_budget_positive_ends_and_first
