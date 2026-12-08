module

public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-! Real degrees of the actual native tree. The root is used only for its
existing parent order; no assumption says which geometric component is
at the root. -/

public section

open scoped BigOperators

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

set_option autoImplicit false
set_option Elab.async false

/-- Count the two actual edge endpoints, without forgetting the parent or
counting an edge as one definite vertex. -/
def treeDegree {n : ℕ} (parent : Fin n → Fin (n+1)) (v : Fin (n+1)) : ℕ :=
  ∑ e : Fin n, ((if parent e = v then 1 else 0) + (if e.succ = v then 1 else 0))

/-- Both incidences of each existing edge contribute exactly once. -/
theorem treeDegree_sum {n : ℕ} (parent : Fin n → Fin (n+1)) :
    (∑ v, treeDegree parent v) + 2 = (n+1) * 2 := by
  unfold treeDegree
  rw [Finset.sum_comm]
  have h (e : Fin n) :
      (∑ v : Fin (n+1), ((if parent e = v then (1:ℕ) else 0) +
          (if e.succ = v then 1 else 0))) = 2 := by
    rw [Finset.sum_add_distrib]
    simp
  simp only [h]
  simp [Nat.add_mul]

/-- A native tree with an edge has no isolated vertices. In particular its
combinatorial root meets the actual first edge, irrespective of its type. -/
theorem treeDegree_pos {n : ℕ} (hn : 0 < n) (parent : Fin n → Fin (n+1))
    (hParent : ∀ e, parent e < e.succ) (v : Fin (n+1)) : 0 < treeDegree parent v := by
  refine Fin.cases ?_ ?_ v
  · let e : Fin n := ⟨0,hn⟩
    have hRoot : parent e = 0 := Fin.ext (by
      have hh : (parent e).val < 1 := hParent e
      change (parent e).val = 0
      omega)
    apply lt_of_lt_of_le (b := 1) (by decide)
    have h := Finset.single_le_sum
      (f := fun i : Fin n ↦ (if parent i = 0 then (1:ℕ) else 0) + (if i.succ = 0 then 1 else 0))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)
    have h1 : 1 ≤ (if parent e = 0 then (1:ℕ) else 0) + (if e.succ = 0 then 1 else 0) := by
      rw [hRoot,ite_eq_left rfl]
      exact Nat.le_add_right _ _
    exact h1.trans h
  · intro e
    apply lt_of_lt_of_le (b := 1) (by decide)
    have h := Finset.single_le_sum
      (f := fun i : Fin n ↦ (if parent i = e.succ then (1:ℕ) else 0) +
        (if i.succ = e.succ then 1 else 0))
      (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ e)
    exact (show 1 ≤ (if parent e = e.succ then (1:ℕ) else 0) + 1 from Nat.le_add_left 1 _).trans
      (by simpa only [treeDegree,ite_true] using h)

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.treeDegree_sum' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.treeDegree_sum

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.treeDegree_pos' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.treeDegree_pos
