module

public import JainFirst.NativeInterface.V2.Boundary
public import Mathlib.Data.Fintype.BigOperators
import all JainFirst.NativeInterface.V2.Boundary

/-! Literal external and internal slot accounting of a bubbled unary limit.
Non-main vertices have no chord slots and may be present in arbitrary number;
no root orientation, small-energy, or no-ghost hypothesis is imposed. -/
public section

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

/-- The exact breaking edges of the given tree. -/
noncomputable def breakingEdges (b : FullBuildingData D J) : Finset (Fin b.edges) := by
  classical
  exact Finset.univ.filter (fun e ↦ ∃ i j, b.link e = BuildingLink.breaking i j)

theorem mem_breakingEdges (b : FullBuildingData D J) (e : Fin b.edges) :
    e ∈ breakingEdges b ↔ ∃ i j, b.link e = BuildingLink.breaking i j := by
  simp [breakingEdges]

/-- Every available end of the given actual unary limit is accounted for
by its two original unconsumed external slots or by one side of an actual
breaking edge. The proof does not exclude bubble vertices. -/
theorem unary_literal_end_slot_upper_bound
    {X : Fin 2 → O}
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last 1))}
    {u : ℕ → D.Configurations X x z} {b : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J X x z u b) :
    (∑ v, ((b.val.component v).ends D J).length) ≤
      2 + (breakingEdges b.val).card * 2 := by
  classical
  obtain ⟨_,_,_,_,_,_,_,⟨external,_,hExternal,hUnpaired,_⟩,_,_,_,_⟩ := h
  let V := Fin (b.val.edges+1)
  let ends (v : V) := (b.val.component v).ends D J
  let Slots := Σ v : V, Fin (ends v).length
  let E' := Fin b.val.edges
  let isBreak (e : E') := ∃ i j, b.val.link e = BuildingLink.breaking i j
  let Break := {e : E' // isBreak e}
  have hFlags (e : Break) : ∃ i j,
      b.val.link e.1 = .breaking i j ∧
      i < (ends (b.val.parent e.1)).length ∧ j < (ends e.1.succ).length := by
    obtain ⟨i,j,hij⟩ := e.2
    have hm := b.property.2.1 e.1
    rw [hij] at hm
    obtain ⟨_,_,c,hc₁,hc₂⟩ := hm
    exact ⟨i,j,hij,(List.getElem?_eq_some_iff.1 hc₁).choose,
      (List.getElem?_eq_some_iff.1 hc₂).choose⟩
  choose i j hIJ using hFlags
  let liftExt (k : Fin 2) : Slots :=
    ⟨(external k).1,⟨(external k).2,(List.getElem?_eq_some_iff.1 (hExternal k)).choose⟩⟩
  let liftEdge (e : Break) (edgeSide : Bool) : Slots :=
    if edgeSide then ⟨b.val.parent e.1, ⟨i e,(hIJ e).2.1⟩⟩
    else ⟨e.1.succ,⟨j e,(hIJ e).2.2⟩⟩
  let f : Fin 2 ⊕ (Break × Bool) → Slots :=
    Sum.elim liftExt fun e ↦ liftEdge e.1 e.2
  have hf : Surjective f := by
    rintro ⟨v,k⟩
    by_cases hUsed : ∃ (e : E') (i' j' : ℕ), b.val.link e = .breaking i' j' ∧
        ((b.val.parent e = v ∧ i' = k.val) ∨ (e.succ = v ∧ j' = k.val))
    · obtain ⟨e,i',j',hLink,hUse⟩ := hUsed
      let e' : Break := ⟨e,i',j',hLink⟩
      have hh := (hIJ e').1.symm.trans hLink
      injection hh with hI hJ
      rcases hUse with ⟨hp,hk⟩ | ⟨hp,hk⟩
      · refine ⟨Sum.inr (e',true),?_⟩
        change liftEdge e' true = _
        simp only [liftEdge,ite_true]
        apply Sigma.ext hp
        subst v
        exact heq_of_eq (Fin.ext (hI.trans hk))
      · refine ⟨Sum.inr (e',false),?_⟩
        change liftEdge e' false = _
        simp only [liftEdge,Bool.false_eq_true,ite_false]
        apply Sigma.ext hp
        subst v
        exact heq_of_eq (Fin.ext (hJ.trans hk))
    · have hK : (ends v)[k.val]? = some (ends v)[k.val] :=
        List.getElem?_eq_getElem k.isLt
      obtain ⟨q,hq⟩ := hUnpaired v k.val ((ends v)[k.val]) hK
        (fun e i' j' hLink ↦ ⟨fun h₁ ↦ hUsed ⟨e,i',j',hLink,Or.inl h₁⟩,
          fun h₂ ↦ hUsed ⟨e,i',j',hLink,Or.inr h₂⟩⟩)
      refine ⟨Sum.inl q,?_⟩
      change liftExt q = _
      obtain ⟨h₁,h₂⟩ := Prod.mk.inj hq
      apply Sigma.ext h₁
      cases h₁
      exact heq_of_eq (Fin.ext h₂)
  have hc : (∑ v : V, (ends v).length) ≤ 2 + Fintype.card Break * 2 := by
    simpa [Slots] using Fintype.card_le_of_surjective f hf
  have hEq : Fintype.card Break = (breakingEdges b.val).card :=
    Fintype.card_of_subtype _ (mem_breakingEdges b.val)
  simpa only [hEq] using hc

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.unary_literal_end_slot_upper_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.unary_literal_end_slot_upper_bound
