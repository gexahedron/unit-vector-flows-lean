module

public import JainFirst.NativeInterface.V2.Boundary
public import Mathlib.Data.Fintype.BigOperators
import all JainFirst.NativeInterface.V2.Boundary

/-!
For the converse to a broken collar, count the *literal* end slots of
the supplied full limit. Once every component has at least two ends,
the two exterior ends and the breaking flags exhaust the available
slots. No extraction, index argument, or choices of substitute limits
are used here.
-/

public section

open Function Set TauCeti
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Unconditional.DesignatedBrokenPairLimits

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

/-- The end-slot count of a given unary full limit. The hypothesis on
end-slot lengths is intentionally explicit: the broad carrier also
admits nullary main polygons, whereas this budget is for components
already known to be of positive arity. -/
theorem end_slots_of_unary_parametrized_limit
    {X : Fin 2 → O}
    {x : ∀ i : Fin 1, D.Generators (X i.castSucc) (X i.succ)}
    {z : D.Generators (X 0) (X (Fin.last 1))}
    {u : ℕ → D.Configurations X x z} {b : ParametrizedBuilding D J}
    (h : ParametrizedConverges D J X x z u b)
    (hLen : ∀ v, 2 ≤ ((b.val.component v).ends D J).length) :
    (∀ v, ((b.val.component v).ends D J).length = 2) ∧
      ∀ e, b.val.link e = .breaking 1 0 := by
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
  have hLow : (b.val.edges+1)*2 ≤ ∑ v : V, (ends v).length := by
    calc
      _ = ∑ _v : V, (2:ℕ) := by simp [V]
      _ ≤ _ := Finset.sum_le_sum (fun v _ ↦ hLen v)
  have hBreakLe : Fintype.card Break ≤ b.val.edges := by
    simpa [Break,E'] using Fintype.card_subtype_le isBreak
  have hBreakEq : Fintype.card Break = b.val.edges := by omega
  have hAll (v : V) : (ends v).length = 2 := by
    by_contra hv
    have hLt : (2:ℕ) < (ends v).length := by
      have hh : 2 ≤ (ends v).length := hLen v
      omega
    have hh : (∑ _w : V,(2:ℕ)) < ∑ w : V,(ends w).length :=
      Finset.sum_lt_sum (fun w _ ↦ hLen w) ⟨v,Finset.mem_univ _,hLt⟩
    have h2 : (∑ _w : V,(2:ℕ)) = (b.val.edges+1)*2 := by simp [V]
    omega
  refine ⟨hAll,fun e ↦ ?_⟩
  have hCount : Fintype.card Break = Fintype.card E' := by simpa [E'] using hBreakEq
  have hSurj := ((Fintype.bijective_iff_injective_and_card
    (fun e : Break ↦ (e.1 : E'))).2 ⟨Subtype.val_injective,hCount⟩).2
  obtain ⟨e',rfl⟩ := hSurj e
  have hLink := (hIJ e').1
  have hIn := (hIJ e').2.1
  have hMatch := b.property.2.1 e'.1
  rw [hLink] at hMatch
  have heq : i e' = 1 := by
    rw [hAll] at hIn
    have hp := hMatch.1
    omega
  rw [hLink,heq,hMatch.2.1]

end JainFirst.Unconditional.DesignatedBrokenPairLimits

/-- info: 'JainFirst.Unconditional.DesignatedBrokenPairLimits.end_slots_of_unary_parametrized_limit' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedBrokenPairLimits.end_slots_of_unary_parametrized_limit
