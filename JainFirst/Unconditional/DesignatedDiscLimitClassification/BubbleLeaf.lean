module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.TreeDegree
public import Mathlib.Data.Finset.Card
import all JainFirst.Unconditional.DesignatedDiscLimitClassification.TreeDegree

/-! A path of rooted breaking edges accounts for all but one main vertex.
Every nonempty complementary bubble forest then has a leaf of its own,
even when the original root is one of the bubbles. -/

public section

open scoped BigOperators

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2700000

/-- A finite actual parent tree with both colours has an edge joining
different colours; this does not select a root in either colour. -/
theorem native_tree_has_cross_colour_edge
    {n : ℕ} (parent : Fin n → Fin (n+1)) (P : Fin (n+1) → Prop)
    (hOrder : ∀ e, parent e < e.succ)
    (hP : ∃ v, P v) (hNot : ∃ v, ¬ P v) :
    ∃ e : Fin n, (P (parent e) ∧ ¬ P e.succ) ∨ (¬ P (parent e) ∧ P e.succ) := by
  classical
  by_contra h
  have hSame (e : Fin n) : P (parent e) ↔ P e.succ := by
    constructor
    · intro hp
      by_contra hn
      exact h ⟨e,Or.inl ⟨hp,hn⟩⟩
    · intro hp
      by_contra hn
      exact h ⟨e,Or.inr ⟨hn,hp⟩⟩
  have hRoot (j : ℕ) : ∀ hj : j < n+1, P ⟨j,hj⟩ ↔ P 0 := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      cases j with
      | zero => rfl
      | succ k =>
        let e : Fin n := ⟨k,Nat.lt_of_succ_lt_succ hj⟩
        change P e.succ ↔ P 0
        exact (hSame e).symm.trans (ih (parent e).val (hOrder e) (parent e).isLt)
  obtain ⟨a,ha⟩ := hP
  obtain ⟨b,hb⟩ := hNot
  exact hb ((hRoot b.val b.isLt).2 ((hRoot a.val a.isLt).1 ha))

/-- If exactly one fewer edge breaks than there are main vertices, then
any actual zero-ended part contains a degree-one bubble vertex. Nothing
about its energy or a choice of root enters this count. -/
theorem native_tree_has_bubble_leaf
    {n : ℕ} (parent : Fin n → Fin (n+1)) (P : Fin (n+1) → Prop)
    (Break : Finset (Fin n)) (hOrder : ∀ e, parent e < e.succ)
    (hP : ∃ v, P v) (hNot : ∃ v, ¬ P v)
    (hB : ∀ e ∈ Break, P (parent e) ∧ P e.succ)
    [DecidablePred P] (hCount : (Finset.univ.filter P).card = Break.card + 1) :
    ∃ v, ¬P v ∧ treeDegree parent v = 1 := by
  let Bubble : Finset (Fin (n+1)) := Finset.univ.filter (fun v ↦ ¬P v)
  let Main : Finset (Fin (n+1)) := Finset.univ.filter P
  have hc : Main.card = Break.card + 1 := hCount
  have hC : Main.card + Bubble.card = n+1 := by
    simpa only [Finset.card_univ,Fintype.card_fin] using
      Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (n+1)))) P
  have hCard : Break.card + Bubble.card = n := by omega
  obtain ⟨e₀,he₀⟩ := native_tree_has_cross_colour_edge parent P hOrder hP hNot
  have heNot : e₀ ∉ Break := fun h ↦
    he₀.elim (fun he ↦ he.2 (hB _ h).2) (fun he ↦ he.1 (hB _ h).1)
  let cost (e : Fin n) : ℕ := (if P (parent e) then 0 else 1) + (if P e.succ then 0 else 1)
  have hSum : (∑ v ∈ Bubble, treeDegree parent v) = ∑ e, cost e := by
    unfold treeDegree
    rw [Finset.sum_comm]
    apply Finset.sum_congr rfl
    intro e _
    unfold cost
    rw [Finset.sum_add_distrib]
    by_cases h₀ : P (parent e) <;> by_cases h₁ : P e.succ <;>
      simp [Bubble,Finset.sum_ite_eq',h₀,h₁,eq_comm]
  let cap (e : Fin n) : ℕ := if e ∈ Break then 0 else 2
  have hCap (e : Fin n) : cost e ≤ cap e := by
    by_cases he : e ∈ Break
    · have hb := hB e he
      simp [cost,cap,he,hb.1,hb.2]
    · simp only [cap,ite_eq_right he,cost]
      split <;> split <;> decide
  have hStrict : cost e₀ < cap e₀ := by
    rcases he₀ with ⟨h₀,h₁⟩ | ⟨h₀,h₁⟩ <;> simp [cost,cap,h₀,h₁,heNot]
  have hCapSum : (∑ e, cap e) = Bubble.card * 2 := by
    have hC' : ((Finset.univ : Finset (Fin n)).filter (fun e ↦ e ∉ Break)).card = Bubble.card := by
      have hs := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin n))) (fun e ↦ e ∈ Break)
      rw [Finset.filter_mem_eq_inter,Finset.univ_inter,Finset.card_univ,Fintype.card_fin] at hs
      omega
    calc
      (∑ e, cap e) = ∑ _e ∈ (Finset.univ : Finset (Fin n)).filter (fun e ↦ e ∉ Break), (2:ℕ) := by
        simp only [cap,Finset.sum_filter]
        apply Finset.sum_congr rfl
        intro e _
        by_cases he : e ∈ Break <;> simp [he]
      _ = Bubble.card * 2 := by simp [hC']
  have hUpper : (∑ v ∈ Bubble, treeDegree parent v) < Bubble.card*2 := by
    rw [hSum,← hCapSum]
    exact Finset.sum_lt_sum (fun e _ ↦ hCap e) ⟨e₀,Finset.mem_univ _,hStrict⟩
  by_contra h
  have hn : 0 < n := (Nat.zero_le e₀.val).trans_lt e₀.isLt
  have hEach (v : Fin (n+1)) (hv : v ∈ Bubble) : 2 ≤ treeDegree parent v := by
    have hp : ¬P v := (Finset.mem_filter.1 hv).2
    have hPos := treeDegree_pos hn parent hOrder v
    have hNe : treeDegree parent v ≠ 1 := fun hv ↦ h ⟨v,hp,hv⟩
    omega
  have hLower : Bubble.card * 2 ≤ ∑ v ∈ Bubble, treeDegree parent v := by
    calc
      Bubble.card * 2 = ∑ _v ∈ Bubble, (2:ℕ) := by simp
      _ ≤ _ := Finset.sum_le_sum hEach
  omega

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.native_tree_has_bubble_leaf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.native_tree_has_bubble_leaf
