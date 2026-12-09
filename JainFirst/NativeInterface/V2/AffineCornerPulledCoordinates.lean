module

public import JainFirst.NativeInterface.V2.AffineCornerNodeLimit
public import JainFirst.NativeInterface.V2.AffineParentMarkOrder
public import JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineCornerNodeLimit
import all JainFirst.NativeInterface.V2.AffineFibreOriginGauge
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.TwoEdgeCorner
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
The exact corner gauge takes the real boundary coordinate by the positive
affine action of the reference path. The output stays the output in every
reference component.
-/

open Complex Filter Function Set TauCeti
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} {T : DomainTree O}

private theorem affinePathScale_pos (T : DomainTree O) (hT : T.Valid) (q : Fin T.edges → ℝ)
    (hq : ∀ e, 0 < q e) (v : Fin (T.edges + 1)) : 0 < (T.affinePathCoefficients hT q v).1 := by
  cases hv : v using Fin.cases with
  | zero => rw [affinePathCoefficients_zero]; exact one_pos
  | succ e =>
    rw [affinePathCoefficients_succ]
    exact mul_pos (affinePathScale_pos T hT q hq (T.parent e))
      (edgeDilation_pos T hT q (fun f ↦ (hq f).le) e (hq e))
termination_by v.val
decreasing_by
  have h : (T.parent e).val < e.succ.val := hT.2.1 e
  simpa only [hv] using h

private theorem realBoundaryPoint_mem_closed (x : ℝ) : realBoundaryPoint x ∈ closedDisc :=
  (bijOn_sub_I_div_add_I_im_nonneg.mapsTo (show 0 ≤ (x : ℂ).im by simp)).1

/-- The coordinate of a parent finite mark in the frame of a reference fibre. -/
def affineCornerPulledCoordinate (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p q : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) (hq : SewingPositive q)
    (v : Fin ((T.affineContract hT p hp).contraction.tree.edges + 1))
    (j : Fin T.sewnArity) : ℝ :=
  let a := (T.affineContract hT p hp).contraction.origin v
  let E := T.affinePathCoefficients hT q.1 a
  (finiteCoordinate (T.affineParentDomain hT q hq) j - E.2) / E.1

theorem affineCornerPulledCoordinate_strictMono (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p q : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) (hq : SewingPositive q)
    (v : Fin ((T.affineContract hT p hp).contraction.tree.edges + 1)) :
    StrictMono (T.affineCornerPulledCoordinate hT p q hp hq v) := by
  intro i j hij
  exact div_lt_div_of_pos_right
    (sub_lt_sub_right (coordinate_strictMono (T.affineParentDomain hT q hq) hij) _)
    (affinePathScale_pos T hT q.1 hq _)

/-- The actual gauge is exactly affine on real boundary coordinates. -/
theorem affineCornerGauge_real (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p q : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) (hq : SewingPositive q)
    (v : Fin ((T.affineContract hT p hp).contraction.tree.edges + 1)) (x : ℝ) :
    let A := T.affineContract hT p hp
    let E := T.affinePathCoefficients hT q.1 (A.contraction.origin v)
    let m := A.contraction.tree.domain v
    let d := T.affineParentDomain hT q hq
    let g := T.affineCornerGauge hT p q hp (fun e ↦ (hq e).le) v
    (outputFrame d).toFun (g.toFun ((outputFrame m).invFun (realBoundaryPoint x))) =
      realBoundaryPoint (E.1 * x + E.2) := by
  let A := T.affineContract hT p hp
  let a := A.contraction.origin v
  let R := outputFrame (A.contraction.tree.domain v)
  let L := outputFrame (T.domain a)
  let B := T.affineContract hT q (fun e ↦ (hq e).le)
  let d := T.affineParentDomain hT q hq
  let E := T.affinePathCoefficients hT q.1 a
  let z := L.invFun (realBoundaryPoint x)
  have hx := realBoundaryPoint_mem_closed x
  have hz : z ∈ closedDisc := L.mapsTo_closed_inv hx
  have hG := affineContract_origin_gauge T hT p hp v hz
  change (A.gauge a).toFun z = R.invFun (L.toFun z) at hG
  change (A.gauge a).toFun z = R.invFun (L.toFun (L.invFun (realBoundaryPoint x))) at hG
  rw [L.inverse.2 hx] at hG
  have h := congrArg (A.gauge a).invFun hG
  rw [(A.gauge a).inverse.1 hz] at h
  change (outputFrame d).toFun ((B.gauge a).toFun ((A.gauge a).invFun (R.invFun (realBoundaryPoint x)))) = _
  rw [← h]
  have hd : (outputFrame d).toFun = (outputFrame (B.contraction.tree.domain 0)).toFun := by
    funext u
    rw [outputFrame_toFun_eq, outputFrame_toFun_eq,
      TwoEdgeCorner.puncture_eq_of_heq_domains (affineContract_positive_root_arity T hT q hq)
        (affineParentDomain_heq T hT q hq) (i := 0) (j := 0) rfl]
  rw [hd]
  exact affinePath_framedGauge_real T hT q hq a x

theorem affineCornerPulledCoordinate_puncture (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p q : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) (hq : SewingPositive q)
    (v : Fin ((T.affineContract hT p hp).contraction.tree.edges + 1)) (j : Fin T.sewnArity) :
    let A := T.affineContract hT p hp
    let m := A.contraction.tree.domain v
    let d := T.affineParentDomain hT q hq
    let g := T.affineCornerGauge hT p q hp (fun e ↦ (hq e).le) v
    g.invFun (d.puncture j.succ) =
      (outputFrame m).invFun (realBoundaryPoint (T.affineCornerPulledCoordinate hT p q hp hq v j)) := by
  let A := T.affineContract hT p hp
  let d := T.affineParentDomain hT q hq
  let m := A.contraction.tree.domain v
  let a := A.contraction.origin v
  let g := T.affineCornerGauge hT p q hp (fun e ↦ (hq e).le) v
  let E := T.affinePathCoefficients hT q.1 a
  let x := T.affineCornerPulledCoordinate hT p q hp hq v j
  have hs : E.1 ≠ 0 := (affinePathScale_pos T hT q.1 hq a).ne'
  have hx : E.1 * x + E.2 = finiteCoordinate d j := by
    change E.1 * ((finiteCoordinate d j - E.2) / E.1) + E.2 = finiteCoordinate d j
    field_simp [hs]
    ring
  let z := (outputFrame m).invFun (realBoundaryPoint x)
  have hz : z ∈ closedDisc := (outputFrame m).mapsTo_closed_inv (realBoundaryPoint_mem_closed x)
  have hd : d.puncture j.succ ∈ closedDisc := Metric.sphere_subset_closedBall (d.puncture_mem_discBoundary _)
  have H := affineCornerGauge_real T hT p q hp hq v x
  change (outputFrame d).toFun (g.toFun z) = realBoundaryPoint (E.1 * x + E.2) at H
  rw [hx, ← outputFrame_input d j] at H
  have h := (outputFrame d).inverse.1.injOn (g.mapsTo_closed hz) hd H
  exact (congrArg g.invFun h.symm).trans (g.inverse.1 hz)

theorem affineCornerGauge_output (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p q : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) (hq : SewingPositive q)
    (v : Fin ((T.affineContract hT p hp).contraction.tree.edges + 1)) :
    let A := T.affineContract hT p hp
    (T.affineCornerGauge hT p q hp (fun e ↦ (hq e).le) v).invFun
      ((T.affineParentDomain hT q hq).puncture 0) = (A.contraction.tree.domain v).puncture 0 := by
  let A := T.affineContract hT p hp
  let B := T.affineContract hT q (fun e ↦ (hq e).le)
  let a := A.contraction.origin v
  let z := (T.domain a).puncture 0
  have hz : z ∈ closedDisc := Metric.sphere_subset_closedBall ((T.domain a).puncture_mem_discBoundary 0)
  have he : B.contraction.vertex a = 0 := Fin.ext (by
    have h := (B.contraction.vertex a).isLt
    have e := affineContract_positive_edges T hT q hq
    change B.contraction.tree.edges = 0 at e
    omega)
  have h := B.outputPoint_eq a
  rw [he] at h
  have hParent : (B.gauge a).toFun z = (T.affineParentDomain hT q hq).puncture 0 := h.trans
    (TwoEdgeCorner.puncture_eq_of_heq_domains (affineContract_positive_root_arity T hT q hq)
      (affineParentDomain_heq T hT q hq) (i := 0) (j := 0) rfl)
  change (A.gauge a).toFun ((B.gauge a).invFun ((T.affineParentDomain hT q hq).puncture 0)) =
    (A.contraction.tree.domain v).puncture 0
  rw [← hParent, (B.gauge a).inverse.1 hz]
  have H := A.outputPoint_eq a
  rw [A.contraction.vertex_origin v] at H
  exact H

end JainFirst.NativeInterface.V2.DomainTree

