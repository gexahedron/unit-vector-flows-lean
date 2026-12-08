module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.EndSlotBudget
public import JainFirst.Unconditional.DesignatedDiscLimitClassification.MainForestBudget
import all JainFirst.NativeInterface.V2.Boundary

/-! Degeneration of unary input keeps a single connected break spine, even
when ordinary bubble nodes exist and the data may be wrongly rooted.
This uses native end accounting and the absence of nullary main equations,
not the desired face classification. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

/-- The original end-spine, independent of the enumeration root. On each
breaking edge the ordered end indices are exactly (1,0), and every main
vertex other than the original first main vertex is the child of a break.
In particular an ordinary node cannot link two main vertices. -/
theorem unary_bubbled_main_spine
    {X : Fin 2 → O}
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last 1))}
    {u : ℕ → D.Configurations X x z} {b : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J X x z u b)
    (hNoOne : ∀ v, ((b.val.component v).ends D J).length ≠ 1) :
    (∀ v, ((b.val.component v).ends D J).length = 0 ∨ ((b.val.component v).ends D J).length = 2) ∧
    (∀ e ∈ breakingEdges b.val, b.val.link e = .breaking 1 0) ∧
    (∀ e p q, b.val.link e = .node p q →
      ((b.val.component (b.val.parent e)).ends D J).length = 0 ∨
        ((b.val.component e.succ).ends D J).length = 0) ∧
    ∃ first : Fin (b.val.edges+1), ((b.val.component first).ends D J).length = 2 ∧
      ((breakingEdges b.val).image Fin.succ) =
        (Finset.univ.filter (fun v ↦ 0 < ((b.val.component v).ends D J).length)).erase first := by
  classical
  let len (v : Fin (b.val.edges+1)) := ((b.val.component v).ends D J).length
  have hSpan (e : Fin b.val.edges) (he : e ∈ breakingEdges b.val) :
      0 < len (b.val.parent e) ∧ 0 < len e.succ := by
    obtain ⟨i,j,hEq⟩ := (mem_breakingEdges b.val e).1 he
    have hm := b.property.2.1 e
    rw [hEq] at hm
    obtain ⟨_,_,q,hi,hj⟩ := hm
    exact ⟨(Nat.zero_le i).trans_lt (List.getElem?_eq_some_iff.1 hi).choose,
      (Nat.zero_le j).trans_lt (List.getElem?_eq_some_iff.1 hj).choose⟩
  have hSome : ∃ v, 0 < len v := by
    obtain ⟨_,_,_,_,_,_,_,⟨external,_,hExt,_,_⟩,_,_,_,_⟩ := h
    exact ⟨(external 0).1,
      (Nat.zero_le _).trans_lt (List.getElem?_eq_some_iff.1 (hExt 0)).choose⟩
  obtain ⟨hLen,first,hFirst,hMin,hImage⟩ := unary_budget_positive_ends_and_first
    len b.val.parent (breakingEdges b.val) b.property.1 hSpan hSome
    (fun v hv ↦ by have hne := hNoOne v; change len v ≠ 1 at hne; omega)
    (unary_literal_end_slot_upper_bound h)
  have hBreak (e : Fin b.val.edges) (he : e ∈ breakingEdges b.val) :
      b.val.link e = .breaking 1 0 := by
    obtain ⟨i,j,hEq⟩ := (mem_breakingEdges b.val e).1 he
    have hm := b.property.2.1 e
    rw [hEq] at hm
    obtain ⟨hi,hj,q,hqi,_⟩ := hm
    have hlt : i < len (b.val.parent e) := (List.getElem?_eq_some_iff.1 hqi).choose
    have h₂ := (hLen (b.val.parent e)).resolve_left (ne_of_gt (hSpan e he).1)
    have heq : i = 1 := by omega
    simpa only [heq,hj] using hEq
  have hNode (e : Fin b.val.edges) (p q : OnePoint ℂ) (he : b.val.link e = .node p q) :
      len (b.val.parent e) = 0 ∨ len e.succ = 0 := by
    by_contra hn
    have hpar : 0 < len (b.val.parent e) := Nat.pos_of_ne_zero (fun h ↦ hn (Or.inl h))
    have hChild : 0 < len e.succ := Nat.pos_of_ne_zero (fun h ↦ hn (Or.inr h))
    have hFirstNe : e.succ ≠ first := by
      intro h
      exact (not_lt_of_ge (hMin _ hpar)) (h ▸ b.property.1 e)
    have hMem : e.succ ∈ (breakingEdges b.val).image Fin.succ := by
      rw [hImage]
      exact Finset.mem_erase.2 ⟨hFirstNe,Finset.mem_filter.2 ⟨Finset.mem_univ _,hChild⟩⟩
    obtain ⟨e',he',heq⟩ := Finset.mem_image.1 hMem
    have hSame : e' = e := Fin.succ_injective _ heq
    subst e'
    have bad : BuildingLink.node p q = .breaking 1 0 := he.symm.trans (hBreak e he')
    exact BuildingLink.noConfusion bad
  exact ⟨hLen,hBreak,hNode,first,(hLen first).resolve_left (ne_of_gt hFirst),hImage⟩

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.unary_bubbled_main_spine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.unary_bubbled_main_spine
