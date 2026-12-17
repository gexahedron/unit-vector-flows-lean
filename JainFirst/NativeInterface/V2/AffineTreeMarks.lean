module

public import JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.AffineSpliceCuts
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.TrackedCornerCharts
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.TwoEdgeCorner
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc
import all JainFirst.Floer.Polygon

/-!
# All component marks survive as points in an affine fibre

At the consumed input, the first inserted child mark represents the old
seam point. This is enough to pull any compact subset of the resulting
punctured surface back into an original punctured surface.
-/

open Function Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer EdgeContraction MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O}

private theorem singleAffine_consumedPoint (hT : T.Valid) (a : Fin T.edges) (r : ℝ)
    (hr : 0 < r) (hr' : r < 1 / 2) :
    let A := singleAffineContraction T hT a r hr hr'
    let U := A.contraction.tree
    (A.gauge (T.parent a)).toFun (T.inputPoint (T.nodalInput a)) ∈
      range (U.domain (A.contraction.vertex (T.parent a))).puncture := by
  let A := singleAffineContraction T hT a r hr hr'
  let U := A.contraction.tree
  let w := A.contraction.vertex (T.parent a)
  let D := sewnDomain hT a r hr hr'
  let d := T.domain (T.parent a)
  let e := T.domain a.succ
  let b := T.slot a
  let hc := childArity_pos hT a
  let j : Fin (mergedArity a) := spliceInput b hc (.inr ⟨0,hc⟩)
  have hM : (retainedVertices a w).val = T.parent a := by
    change (retainedVertices a (contractVertex hT a (T.parent a))).val = _
    rw [retainedVertices_contractVertex, ite_eq_right (hT.2.1 a).ne]
  have har : U.arity w = mergedArity a := ite_eq_left hM
  have hDom : HEq (U.domain w) D := contractEdge_domain_at_merge hT a D w hM
  let i := Fin.cast (congrArg (· + 1) har.symm) j.succ
  refine ⟨i, ?_⟩
  have hP : (U.domain w).puncture i = D.puncture j.succ :=
    TwoEdgeCorner.puncture_eq_of_heq_domains har hDom rfl
  change (U.domain w).puncture i = (A.gauge (T.parent a)).toFun (d.puncture b.succ)
  rw [hP]
  have hG : A.gauge (T.parent a) = outputFrame d := by
    change sewnGauge hT a r hr (T.parent a) = _
    unfold sewnGauge
    rw [ite_eq_right (hT.2.1 a).ne, ite_eq_left rfl]
  rw [hG]
  exact (mergedDomain_child_input d e b hc r hr hr' (⟨0,hc⟩ : Fin (T.arity a.succ))).trans
    (parent_node_image_eq_first_child d e b hc r hr).symm

private theorem singleAffine_maps_input (hT : T.Valid) (a : Fin T.edges) (r : ℝ)
    (hr : 0 < r) (hr' : r < 1 / 2) (x : T.InputFlag) :
    let A := singleAffineContraction T hT a r hr hr'
    let U := A.contraction.tree
    (A.gauge x.1).toFun (T.inputPoint x) ∈ range (U.domain (A.contraction.vertex x.1)).puncture := by
  let A := singleAffineContraction T hT a r hr hr'
  let U := A.contraction.tree
  by_cases hx : x = T.nodalInput a
  · subst x
    exact singleAffine_consumedPoint hT a r hr hr'
  · let X : T.KeptInput {i | i ≠ a} := (surviveOneEquiv a).symm ⟨x, hx⟩
    let y := A.contraction.inputs X
    have hv : y.1 = A.contraction.vertex x.1 := A.contraction.input_vertex X
    let j := Fin.cast (congrArg (fun v ↦ U.arity v + 1) hv) y.2.succ
    refine ⟨j, ?_⟩
    have h1 := A.inputPoint_eq X
    change (A.gauge x.1).toFun (T.inputPoint x) = (U.domain y.1).puncture y.2.succ at h1
    have h2 : (U.domain y.1).puncture y.2.succ = (U.domain (A.contraction.vertex x.1)).puncture j :=
      TwoEdgeCorner.puncture_eq_of_heq_domains (congrArg U.arity hv) (dependent_apply_heq U.domain hv) rfl
    exact (h1.trans h2).symm

private theorem singleAffine_maps_marks (hT : T.Valid) (a : Fin T.edges) (r : ℝ)
    (hr : 0 < r) (hr' : r < 1 / 2) (v : Fin (T.edges + 1)) :
    let A := singleAffineContraction T hT a r hr hr'
    let U := A.contraction.tree
    MapsTo (A.gauge v).toFun (range (T.domain v).puncture)
      (range (U.domain (A.contraction.vertex v)).puncture) := by
  dsimp only
  let A := singleAffineContraction T hT a r hr hr'
  rintro z ⟨i,rfl⟩
  refine Fin.cases ?_ (fun j ↦ ?_) i
  · exact ⟨0, (A.outputPoint_eq v).symm⟩
  · exact singleAffine_maps_input hT a r hr hr' ⟨v,j⟩

set_option maxHeartbeats 1000000 in
private theorem affineBounded_maps_marks (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 ≤ p e) (hF : T.edges ≤ fuel) :
    let A := affineBounded fuel T hT p hp hF
    let U := A.contraction.tree
    ∀ v, MapsTo (A.gauge v).toFun (range (T.domain v).puncture)
      (range (U.domain (A.contraction.vertex v)).puncture) := by
  dsimp only
  induction fuel generalizing T with
  | zero =>
    rw [affineBounded]
    exact fun _ _ hz ↦ hz
  | succ fuel ih =>
    rw [affineBounded]
    by_cases hn : ∀ e, p e = 0
    · rw [dite_eq_left hn]
      exact fun _ _ hz ↦ hz
    · rw [dite_eq_right hn]
      let sewn := Finset.univ.filter (fun e : Fin T.edges ↦ p e ≠ 0)
      have hS : sewn.Nonempty := by
        obtain ⟨e, he⟩ := not_forall.mp hn
        exact ⟨e, Finset.mem_filter.2 ⟨Finset.mem_univ _, he⟩⟩
      let a := sewn.max' hS
      let r := oneNodeScale (p a)
      have hpos : 0 < p a :=
        lt_of_le_of_ne (hp a) ((Finset.mem_filter.1 (Finset.max'_mem sewn hS)).2).symm
      have hr : 0 < r := oneNodeScale_pos hpos
      have hr' : r < 1 / 2 := (oneNodeScale_lt _).trans (by norm_num)
      let A := singleAffineContraction T hT a r hr hr'
      let U := A.contraction.tree
      let q (f : Fin U.edges) := p (A.contraction.retained f).val
      have hq (f : Fin U.edges) : 0 ≤ q f := hp _
      have hFuel : U.edges ≤ fuel := by
        change T.edges - 1 ≤ fuel
        omega
      intro v
      exact (ih U A.contraction.valid q hq hFuel (A.contraction.vertex v)).comp
        (singleAffine_maps_marks hT a r hr hr' v)

/-- The exact affine gauge maps every source puncture to a marked point of its fibre. -/
theorem affineContract_maps_marks (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) :
    let A := T.affineContract hT p hp
    let U := A.contraction.tree
    ∀ v, MapsTo (A.gauge v).toFun (range (T.domain v).puncture)
      (range (U.domain (A.contraction.vertex v)).puncture) :=
  affineBounded_maps_marks T.edges T hT p.1 hp le_rfl

theorem affineContract_inverse_maps_surface (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) (v : Fin (T.edges + 1)) :
    let A := T.affineContract hT p hp
    let U := A.contraction.tree
    MapsTo (A.gauge v).invFun (U.domain (A.contraction.vertex v)).surface (T.domain v).surface := by
  let A := T.affineContract hT p hp
  let U := A.contraction.tree
  exact fun _ hz ↦ inv_mem_surface_of_mark_image (T.domain v) (U.domain (A.contraction.vertex v))
    (A.gauge v) (affineContract_maps_marks T hT p hp v) hz

end JainFirst.NativeInterface.V2.DomainTree

