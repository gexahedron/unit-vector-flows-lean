module

public import JainFirst.Unconditional.DesignatedDiscLimitClassification.MainForest
public import JainFirst.Unconditional.DesignatedBrokenPairLimits.ChainShape
public import Mathlib.Data.Finset.Sort
import all JainFirst.Unconditional.DesignatedBrokenPairLimits.ChainShape

/-! Extract the actual ordered principal chain after omitting zero-ended
vertices. The order is the original vertex order restricted to the true
main vertices, not a rerooted building or a replacement subsequence. -/

@[expose] public noncomputable section

open Function Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.DesignatedDiscLimitClassification

open JainFirst.NativeInterface.V2
open JainFirst.Unconditional.DesignatedBrokenPairLimits

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2800000

variable {E H M O : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {L : O → Set M}
  {D : JainFirst.NativeInterface.Geometry (form := form) L} {J : O → SmoothAlmostComplexStructure I M}

/-- Actual unary breaking flags cannot be used twice even with
unrelated ordinary nodes in the same list of flags. -/
theorem native_break_parents_injective
    (B : ParametrizedBuilding D J)
    (hLen : ∀ v, ((B.val.component v).ends D J).length = 0 ∨
      ((B.val.component v).ends D J).length = 2)
    (hBreak : ∀ e ∈ breakingEdges B.val,B.val.link e = .breaking 1 0) :
    InjOn B.val.parent (breakingEdges B.val : Set (Fin B.val.edges)) := by
  classical
  intro i hi j hj hp
  by_contra hne
  wlog hlt : i < j generalizing i j
  · exact this hj hi hp.symm (Ne.symm hne) (lt_of_le_of_ne (le_of_not_gt hlt) (Ne.symm hne))
  let v := B.val.parent i
  have hm := B.property.2.1 i
  rw [hBreak i hi] at hm
  obtain ⟨_,_,q,hq,_⟩ := hm
  have hPos : 0 < ((B.val.component v).ends D J).length :=
    (Nat.zero_le _).trans_lt (List.getElem?_eq_some_iff.1 hq).choose
  obtain ⟨p,hp'⟩ := component_endPoint_one_of_two (B.val.component v)
    ((hLen v).resolve_left (ne_of_gt hPos))
  have hND := B.property.2.2.1 v
  unfold graphFlags at hND
  rw [List.nodup_flatten] at hND
  have hPair := hND.2
  rw [List.pairwise_ofFn] at hPair
  apply hPair (i := i) (j := j) hlt (a := p)
  · have hV : B.val.parent i = v := rfl
    simp [hBreak i hi,hV,hp']
  · have hV : B.val.parent j = v := hp.symm
    simp [hBreak j hj,hV,hp']

/-- Enumerate exactly the real main vertices, together with every real
breaking edge and its actual original endpoints. -/
theorem ordered_actual_break_spine {n : ℕ} (parent : Fin n → Fin (n+1))
    (hOrder : ∀ e,parent e < e.succ)
    (Main : Finset (Fin (n+1))) (Break : Finset (Fin n))
    (first : Fin (n+1)) (hFirst : first ∈ Main)
    (hMin : ∀ v ∈ Main, first ≤ v)
    (hImage : Break.image Fin.succ = Main.erase first)
    (hPar : ∀ e ∈ Break,parent e ∈ Main) (hInj : InjOn parent (Break : Set (Fin n))) :
    ∃ N : ℕ, ∃ index : Fin (N+1) ↪o Fin (n+1),
      Finset.image index Finset.univ = Main ∧ index 0 = first ∧
      ∀ j : Fin N, ∃ e ∈ Break,parent e = index j.castSucc ∧ e.succ = index j.succ := by
  classical
  let N := Main.card - 1
  have hM : 0 < Main.card := Finset.card_pos.2 ⟨first,hFirst⟩
  have hN : Main.card = N+1 := by dsimp [N]; omega
  let I := Main.orderIsoOfFin hN
  let index := Main.orderEmbOfFin hN
  have hIndex (j : Fin (N+1)) : (I j).val = index j := rfl
  have hFirst' : index 0 = first := by
    refine le_antisymm ?_ (hMin _ (I 0).property)
    let j := I.symm ⟨first,hFirst⟩
    have h₀ : index 0 ≤ index j := index.monotone (Fin.zero_le _)
    have hEq : index j = first := by rw [← hIndex,I.apply_symm_apply]
    exact hEq ▸ h₀
  have hChild (j : Fin N) : ∃ e ∈ Break,e.succ = index j.succ := by
    have hne : index j.succ ≠ first :=
      fun h ↦ Fin.succ_ne_zero j (index.injective (h.trans hFirst'.symm))
    have hm : index j.succ ∈ Main.erase first :=
      Finset.mem_erase.2 ⟨hne,(I j.succ).property⟩
    exact Finset.mem_image.1 (hImage.symm ▸ hm)
  choose edge he hE using hChild
  let p (j : Fin N) := I.symm ⟨parent (edge j), hPar _ (he j)⟩
  have hp (j : Fin N) : index (p j) = parent (edge j) := by
    rw [← hIndex]
    exact congrArg Subtype.val (I.apply_symm_apply _)
  have hP (j : Fin N) : p j < j.succ := by
    have h := hOrder (edge j)
    rw [← hp j,hE j] at h
    exact index.lt_iff_lt.mp h
  have hPInj : Injective p := by
    intro i j hi
    have hParEq : parent (edge i) = parent (edge j) := by rw [← hp i,← hp j,hi]
    have hEE := hInj (he i) (he j) hParEq
    have hId : index i.succ = index j.succ := by rw [← hE i,← hE j,hEE]
    exact Fin.succ_injective _ (index.injective hId)
  have hc := parent_eq_castSucc_of_injective p hP hPInj
  refine ⟨N,index,Finset.image_orderEmbOfFin_univ _ _,hFirst',fun j ↦ ⟨edge j,he j,?_,hE j⟩⟩
  rw [← hp j,hc j]

end JainFirst.Unconditional.DesignatedDiscLimitClassification

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.native_break_parents_injective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.native_break_parents_injective

/-- info: 'JainFirst.Unconditional.DesignatedDiscLimitClassification.ordered_actual_break_spine' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DesignatedDiscLimitClassification.ordered_actual_break_spine
