module

public import JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.TrackedCornerPlumbing
import all JainFirst.NativeInterface.V2.TrackedCornerCharts
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.TwoEdgeCorner
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc
import all JainFirst.Floer.Polygon

/-!
# Finite geometric contractions of stable domain trees

Compose the actual affine disc gauges of each splice. Every surviving input
lands on its corresponding mark in the resulting fibre domain.
-/

open Filter Function Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer EdgeContraction MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O} {hT : T.Valid}

/-- The actual boundary puncture of an input flag. -/
def inputPoint (T : DomainTree O) (x : T.InputFlag) : ℂ :=
  (T.domain x.1).puncture x.2.succ

/-- Actual fibre domains and component gauges, with the surviving markers. -/
structure AffineContraction (T : DomainTree O) (hT : T.Valid) (keep : Set (Fin T.edges)) where
  contraction : EdgeSetContraction T hT keep
  gauge : Fin (T.edges + 1) → DiscAutomorphism
  inputPoint_eq : ∀ x : T.KeptInput keep,
    (gauge x.val.1).toFun (T.inputPoint x.val) = contraction.tree.inputPoint (contraction.inputs x)
  outputPoint_eq : ∀ v, (gauge v).toFun ((T.domain v).puncture 0) =
    (contraction.tree.domain (contraction.vertex v)).puncture 0

private def sewnDomain (hT : T.Valid) (a : Fin T.edges) (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) :
    Domain (mergedArity a) :=
  mergedDomain (T.domain (T.parent a)) (T.domain a.succ) (T.slot a) (childArity_pos hT a) r hr hr'

private def sewnGauge (hT : T.Valid) (a : Fin T.edges) (r : ℝ) (hr : 0 < r) (v : Fin (T.edges + 1)) :
    DiscAutomorphism := by
  classical
  exact if v = a.succ then
    childGauge (T.domain (T.parent a)) (T.domain a.succ) (T.slot a) (childArity_pos hT a) r hr
  else if v = T.parent a then outputFrame (T.domain (T.parent a)) else DiscAutomorphism.refl

private theorem contractInput_inputPoint_at_merge (hT : T.Valid) (a : Fin T.edges)
    (D : Domain (mergedArity a)) (x : T.SurvivingInput a)
    (hMerge : (retainedVertices a (contractInput hT a x).1).val = T.parent a)
    (j : Fin (mergedArity a)) (hj : (contractInput hT a x).2.val = j.val) :
    (contractEdge hT a D).inputPoint (contractInput hT a x) = D.puncture j.succ := by
  have har : contractedArity a (contractInput hT a x).1 = mergedArity a := ite_eq_left hMerge
  have hd := contractEdge_domain_at_merge hT a D (contractInput hT a x).1 hMerge
  apply TwoEdgeCorner.puncture_eq_of_heq_domains har hd
  exact congrArg (· + 1) hj

private theorem singleAffine_inputPoint (hT : T.Valid) (a : Fin T.edges) (r : ℝ) (hr : 0 < r)
    (hr' : r < 1 / 2) (x : T.SurvivingInput a) :
    (sewnGauge hT a r hr x.val.1).toFun (T.inputPoint x.val) =
      (contractEdge hT a (sewnDomain hT a r hr hr')).inputPoint (contractInput hT a x) := by
  rcases x with ⟨⟨v, i⟩, hx⟩
  by_cases hc : v = a.succ
  · subst v
    let x : T.SurvivingInput a := ⟨⟨a.succ, i⟩, hx⟩
    let j : Fin (mergedArity a) := spliceInput (T.slot a) (childArity_pos hT a) (.inr i)
    have hMerge : (retainedVertices a (contractInput hT a x).1).val = T.parent a := by
      change (retainedVertices a (contractVertex hT a a.succ)).val = T.parent a
      rw [retainedVertices_contractVertex, ite_eq_left rfl]
    have hj : (contractInput hT a x).2.val = j.val := contractInput_slot_child hT a x rfl
    change (sewnGauge hT a r hr a.succ).toFun ((T.domain a.succ).puncture i.succ) = _
    rw [contractInput_inputPoint_at_merge hT a (sewnDomain hT a r hr hr') x hMerge j hj]
    unfold sewnGauge
    rw [ite_eq_left rfl]
    exact (mergedDomain_child_input _ _ _ _ _ _ _ i).symm
  · by_cases hp : v = T.parent a
    · subst v
      let x : T.SurvivingInput a := ⟨⟨T.parent a, i⟩, hx⟩
      have hi : i ≠ T.slot a := by
        intro he
        subst i
        exact hx rfl
      let j : Fin (mergedArity a) := spliceInput (T.slot a) (childArity_pos hT a) (.inl ⟨i, hi⟩)
      have hMerge : (retainedVertices a (contractInput hT a x).1).val = T.parent a := by
        change (retainedVertices a (contractVertex hT a (T.parent a))).val = T.parent a
        rw [retainedVertices_contractVertex, ite_eq_right hc]
      have hj : (contractInput hT a x).2.val = j.val := contractInput_slot_parent hT a x rfl
      change (sewnGauge hT a r hr (T.parent a)).toFun ((T.domain (T.parent a)).puncture i.succ) = _
      rw [contractInput_inputPoint_at_merge hT a (sewnDomain hT a r hr hr') x hMerge j hj]
      unfold sewnGauge
      rw [ite_eq_right hc, ite_eq_left rfl]
      exact (mergedDomain_parent_input _ _ _ _ _ _ _ ⟨i, hi⟩).symm
    · let x : T.SurvivingInput a := ⟨⟨v, i⟩, hx⟩
      let U := contractEdge hT a (sewnDomain hT a r hr hr')
      let y := contractInput hT a x
      have hRetained : (retainedVertices a y.1).val = v := by
        change (retainedVertices a (contractVertex hT a v)).val = v
        rw [retainedVertices_contractVertex, ite_eq_right hc]
      have hne : (retainedVertices a y.1).val ≠ T.parent a := hRetained ▸ hp
      have har : U.arity y.1 = T.arity v := by
        change contractedArity a y.1 = T.arity v
        unfold contractedArity
        rw [ite_eq_right hne, hRetained]
      have hd : HEq (U.domain y.1) (T.domain v) := by
        change HEq (contractedDomain a (sewnDomain hT a r hr hr') y.1) (T.domain v)
        unfold contractedDomain
        split
        · rename_i hbad
          exact (hne hbad).elim
        · exact (mpr_heq_of_sort_eq _ _).trans (dependent_apply_heq T.domain hRetained)
      have hs : y.2.val = i.val := contractInput_slot_other hT a x hc hp
      change (sewnGauge hT a r hr v).toFun ((T.domain v).puncture i.succ) = (U.domain y.1).puncture y.2.succ
      unfold sewnGauge
      rw [ite_eq_right hc, ite_eq_right hp]
      apply Eq.symm
      exact TwoEdgeCorner.puncture_eq_of_heq_domains har hd (congrArg (· + 1) hs)

private theorem singleAffine_outputPoint (hT : T.Valid) (a : Fin T.edges) (r : ℝ) (hr : 0 < r)
    (hr' : r < 1 / 2) (v : Fin (T.edges + 1)) :
    (sewnGauge hT a r hr v).toFun ((T.domain v).puncture 0) =
      ((contractEdge hT a (sewnDomain hT a r hr hr')).domain (contractVertex hT a v)).puncture 0 := by
  let d := sewnDomain hT a r hr hr'
  let u := contractVertex hT a v
  let U := contractEdge hT a d
  have hmerged (h : (retainedVertices a u).val = T.parent a) : (U.domain u).puncture 0 = 1 := by
    have har : U.arity u = mergedArity a := ite_eq_left h
    have hd := contractEdge_domain_at_merge hT a d u h
    have hEq := TwoEdgeCorner.puncture_eq_of_heq_domains har hd (i := 0) (j := 0) rfl
    exact hEq.trans (mergedDomain_output _ _ _ _ _ _ _)
  change (sewnGauge hT a r hr v).toFun ((T.domain v).puncture 0) = (U.domain u).puncture 0
  by_cases hc : v = a.succ
  · have h : (retainedVertices a u).val = T.parent a := by
      change (retainedVertices a (contractVertex hT a v)).val = T.parent a
      rw [retainedVertices_contractVertex, ite_eq_left hc]
    rw [hmerged h, hc, sewnGauge, ite_eq_left rfl]
    exact childGauge_output _ _ _ _ _ _
  · by_cases hp : v = T.parent a
    · have h : (retainedVertices a u).val = T.parent a := by
        change (retainedVertices a (contractVertex hT a v)).val = T.parent a
        rw [retainedVertices_contractVertex, ite_eq_right hc, hp]
      rw [hmerged h, sewnGauge, ite_eq_right hc, ite_eq_left hp, hp]
      exact outputFrame_output _
    · have hRetained : (retainedVertices a u).val = v := by
        change (retainedVertices a (contractVertex hT a v)).val = v
        rw [retainedVertices_contractVertex, ite_eq_right hc]
      have hne : (retainedVertices a u).val ≠ T.parent a := hRetained ▸ hp
      have har : U.arity u = T.arity v := by
        change contractedArity a u = T.arity v
        unfold contractedArity
        rw [ite_eq_right hne, hRetained]
      have hd : HEq (U.domain u) (T.domain v) := by
        change HEq (contractedDomain a d u) (T.domain v)
        unfold contractedDomain
        split
        · rename_i hbad
          exact (hne hbad).elim
        · exact (mpr_heq_of_sort_eq _ _).trans (dependent_apply_heq T.domain hRetained)
      rw [sewnGauge, ite_eq_right hc, ite_eq_right hp]
      exact (TwoEdgeCorner.puncture_eq_of_heq_domains har hd (i := 0) (j := 0) rfl).symm

/-- A single sew using an actual conformal domain and both component gauges. -/
def singleAffineContraction (T : DomainTree O) (hT : T.Valid) (a : Fin T.edges)
    (r : ℝ) (hr : 0 < r) (hr' : r < 1 / 2) : AffineContraction T hT {e | e ≠ a} where
  contraction := singleEdgeContraction hT a (sewnDomain hT a r hr hr')
  gauge := sewnGauge hT a r hr
  inputPoint_eq x := singleAffine_inputPoint hT a r hr hr' (surviveOneEquiv a x)
  outputPoint_eq := singleAffine_outputPoint hT a r hr hr'

private def affineIdentity (T : DomainTree O) (hT : T.Valid) (keep : Set (Fin T.edges))
    (h : ∀ e, e ∈ keep) : AffineContraction T hT keep where
  contraction := T.retainAllContraction hT keep h
  gauge := fun _ ↦ DiscAutomorphism.refl
  inputPoint_eq _ := rfl
  outputPoint_eq _ := rfl

namespace AffineContraction

variable {step keep : Set (Fin T.edges)}

/-- Compose conformal maps in the same order as the edge contractions. -/
def trans (A : AffineContraction T hT step) (hsub : keep ⊆ step)
    (B : AffineContraction A.contraction.tree A.contraction.valid (A.contraction.pullbackKeep keep)) :
    AffineContraction T hT keep where
  contraction := A.contraction.compose hsub B.contraction
  gauge v := (A.gauge v).trans (B.gauge (A.contraction.vertex v))
  inputPoint_eq x := by
    let old := EdgeSetContraction.liftKeptInput hsub x
    let mid := EdgeSetContraction.restrictInputs A.contraction hsub x
    have h1 := A.inputPoint_eq old
    have h2 := B.inputPoint_eq mid
    have hv : mid.val.1 = A.contraction.vertex x.val.1 := A.contraction.input_vertex old
    change (B.gauge mid.val.1).toFun (A.contraction.tree.inputPoint (A.contraction.inputs old)) =
      B.contraction.tree.inputPoint (B.contraction.inputs mid) at h2
    rw [hv] at h2
    exact (congrArg (B.gauge (A.contraction.vertex x.val.1)).toFun h1).trans h2
  outputPoint_eq v :=
    (congrArg (B.gauge (A.contraction.vertex v)).toFun (A.outputPoint_eq v)).trans
      (B.outputPoint_eq (A.contraction.vertex v))

end AffineContraction

private def affineBounded : (fuel : ℕ) → (T : DomainTree O) → (hT : T.Valid) →
    (p : Fin T.edges → ℝ) → (∀ e, 0 ≤ p e) → T.edges ≤ fuel →
    AffineContraction T hT {e | p e = 0}
  | 0, T, hT, p, _, hb => affineIdentity T hT _ (fun e ↦ by have := e.isLt; omega)
  | fuel + 1, T, hT, p, hp, hb => by
    classical
    by_cases hall : ∀ e, p e = 0
    · exact affineIdentity T hT _ hall
    · let sewn := Finset.univ.filter (fun e : Fin T.edges ↦ p e ≠ 0)
      have hn : sewn.Nonempty := by
        obtain ⟨e, he⟩ := not_forall.mp hall
        exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
      let a := sewn.max' hn
      have ha : p a ≠ 0 := (Finset.mem_filter.1 (Finset.max'_mem sewn hn)).2
      let first := singleAffineContraction T hT a (oneNodeScale (p a))
        (oneNodeScale_pos (lt_of_le_of_ne (hp a) ha.symm)) ((oneNodeScale_lt _).trans (by norm_num))
      have hsub : {e | p e = 0} ⊆ {e | e ≠ a} := fun e he hEq ↦ ha (hEq ▸ he)
      have hbound : first.contraction.tree.edges ≤ fuel := by
        change T.edges - 1 ≤ fuel
        omega
      exact first.trans hsub (affineBounded fuel first.contraction.tree first.contraction.valid
        (fun e ↦ p (first.contraction.retained e).val) (fun e ↦ hp (first.contraction.retained e).val) hbound)

/-- The actual domains and composed rescalings at every corner of any stable tree. -/
def affineContract (T : DomainTree O) (hT : T.Valid) {b : ℕ} (p : SewingParameters T.edges b)
    (hp : ∀ e, 0 ≤ p.1 e) : AffineContraction T hT {e | p.1 e = 0} :=
  affineBounded T.edges T hT p.1 hp le_rfl

private theorem affineBounded_ordered (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 ≤ p e) (hf : T.edges ≤ fuel) :
    (affineBounded fuel T hT p hp hf).contraction.OrderedSplices := by
  induction fuel generalizing T with
  | zero =>
    rw [affineBounded]
    exact .retainAll _ _ _ _
  | succ fuel ih =>
    rw [affineBounded]
    split
    · exact .retainAll _ _ _ _
    · exact .splice _ _ _ _ (ih _ _ _ _ _)

theorem affineContract_ordered (T : DomainTree O) (hT : T.Valid) {b : ℕ} (p : SewingParameters T.edges b)
    (hp : ∀ e, 0 ≤ p.1 e) : (T.affineContract hT p hp).contraction.OrderedSplices :=
  affineBounded_ordered T.edges T hT p.1 hp le_rfl

theorem affineContract_matches (T : DomainTree O) (hT : T.Valid) {b : ℕ} (p : SewingParameters T.edges b)
    (hp : ∀ e, 0 ≤ p.1 e) : CornerTreeMatches T hT p (T.affineContract hT p hp).contraction.tree :=
  (T.affineContract hT p hp).contraction.cornerTreeMatches (T.affineContract_ordered hT p hp)

end JainFirst.NativeInterface.V2.DomainTree

