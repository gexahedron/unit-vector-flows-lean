module

public import JainFirst.NativeInterface.V2.AffineBodyEdgeComparison
public import JainFirst.NativeInterface.V2.AffineBodyMarkOrder
public import JainFirst.NativeInterface.V2.AffineMovingPaths
import all JainFirst.NativeInterface.V2.AffineBodyEdgeComparison
import all JainFirst.NativeInterface.V2.AffineBodyMarkOrder
import all JainFirst.NativeInterface.V2.AffineBodyParent
import all JainFirst.NativeInterface.V2.AffineBodyAnchors
import all JainFirst.NativeInterface.V2.AffineMovingPaths
import all JainFirst.NativeInterface.V2.AffineCornerMarkerLimits
import all JainFirst.NativeInterface.V2.AffineCornerPulledCoordinates
import all JainFirst.NativeInterface.V2.AffineParentMarkOrder
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineTreePathGauge
import all JainFirst.NativeInterface.V2.AffineTreeParent
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffinePositiveTreeLimit
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.TwoEdgeCorner
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Disc

/-!
# Finite marks in the actual moving corner gauges

The body chart preserves the original output frame. The same source
half-plane coordinates are therefore used by the frozen corner and the
actual moving positive affine gauges.
-/

open Filter Function Metric Set
open scoped Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

private theorem affineBodyPositiveRoot_domain_heq (T : DomainTree O) (hT : T.Valid)
    (q : SewingParameters T.edges T.bodyCount) (hq : SewingPositive q) :
    let ds := T.bodyDomains hT q.2
    let A := (T.withComponentDomains ds).affineContract (withComponentDomains_valid hT ds) q
      (fun e ↦ (hq e).le)
    HEq (A.contraction.tree.domain 0) (T.affineBodyPositiveDomain hT q hq) :=
  (affineParentDomain_heq (T.withComponentDomains (T.bodyDomains hT q.2))
    (withComponentDomains_valid hT (T.bodyDomains hT q.2)) q hq).trans (T.affineBodyPositiveDomain_heq hT q hq)

private theorem affineBodyPositiveRoot_puncture_zero (T : DomainTree O) (hT : T.Valid)
    (q : SewingParameters T.edges T.bodyCount) (hq : SewingPositive q) :
    let ds := T.bodyDomains hT q.2
    let A := (T.withComponentDomains ds).affineContract (withComponentDomains_valid hT ds) q
      (fun e ↦ (hq e).le)
    (A.contraction.tree.domain 0).puncture 0 = (T.affineBodyPositiveDomain hT q hq).puncture 0 := by
  let ds := T.bodyDomains hT q.2
  let U := T.withComponentDomains ds
  let hU := withComponentDomains_valid hT ds
  have hA := (affineContract_positive_root_arity U hU q hq).trans (withComponentDomains_sewnArity T ds)
  exact TwoEdgeCorner.puncture_eq_of_heq_domains hA (affineBodyPositiveRoot_domain_heq T hT q hq) rfl

theorem affineBodyCornerGauge_real (T : DomainTree O) (hT : T.Valid)
    (p q : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e) (hq : SewingPositive q)
    (v : Fin ((((T.withComponentDomains (T.bodyDomains hT p.2)).affineContract
      (withComponentDomains_valid hT (T.bodyDomains hT p.2)) p hp).contraction.tree.edges) + 1)) (x : ℝ) :
    let U (r : SewingParameters T.edges T.bodyCount) := T.withComponentDomains (T.bodyDomains hT r.2)
    let hU (r : SewingParameters T.edges T.bodyCount) := withComponentDomains_valid hT (T.bodyDomains hT r.2)
    let A := (U p).affineContract (hU p) p hp
    let E := (U q).affinePathCoefficients (hU q) q.1 (A.contraction.origin v)
    let d := T.affineBodyPositiveDomain hT q hq
    let m := A.contraction.tree.domain v
    let g := T.affineBodyCornerGauge hT p q hp hq v
    (outputFrame d).toFun (g.toFun ((outputFrame m).invFun (realBoundaryPoint x))) =
      realBoundaryPoint (E.1 * x + E.2) := by
  dsimp only
  let U (r : SewingParameters T.edges T.bodyCount) := T.withComponentDomains (T.bodyDomains hT r.2)
  let hU (r : SewingParameters T.edges T.bodyCount) := withComponentDomains_valid hT (T.bodyDomains hT r.2)
  let A := (U p).affineContract (hU p) p hp
  let B := (U q).affineContract (hU q) q (fun e ↦ (hq e).le)
  let a := A.contraction.origin v
  let E := (U q).affinePathCoefficients (hU q) q.1 a
  let R := outputFrame (A.contraction.tree.domain v)
  let d := T.affineBodyPositiveDomain hT q hq
  let L := outputFrame ((U p).domain a)
  let z := L.invFun (realBoundaryPoint x)
  have hz : z ∈ closedDisc := L.mapsTo_closed_inv (realBoundaryPoint_mem_closed x)
  have hA := affineCornerOrigin_real (U p) (hU p) p hp v x
  change (A.gauge a).toFun z = R.invFun (realBoundaryPoint x) at hA
  have hZ := congrArg (A.gauge a).invFun hA
  rw [(A.gauge a).inverse.1 hz] at hZ
  have hP : (outputFrame d).toFun = (outputFrame (B.contraction.tree.domain 0)).toFun := by
    funext u
    rw [outputFrame_toFun_eq, outputFrame_toFun_eq, affineBodyPositiveRoot_puncture_zero T hT q hq]
  have hR : outputFrame ((U q).domain a) = L := by
    change outputFrame (T.bodyDomains hT q.2 a) = outputFrame (T.bodyDomains hT p.2 a)
    rw [T.bodyDomains_outputFrame hT q.2, T.bodyDomains_outputFrame hT p.2]
  change (outputFrame d).toFun ((B.gauge a).toFun ((A.gauge a).invFun (R.invFun (realBoundaryPoint x)))) = _
  rw [← hZ, hP]
  have H := affinePath_framedGauge_real (U q) (hU q) q hq a x
  dsimp only at H
  rw [hR] at H
  exact H

/-- The real coordinate of a moving parent mark pulled back to the exact
reference output frame of the limiting corner component. -/
def affineBodyCornerPulledCoordinate (T : DomainTree O) (hT : T.Valid)
    (p q : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e) (hq : SewingPositive q)
    (v : Fin ((((T.withComponentDomains (T.bodyDomains hT p.2)).affineContract
      (withComponentDomains_valid hT (T.bodyDomains hT p.2)) p hp).contraction.tree.edges) + 1))
    (j : Fin T.sewnArity) : ℝ :=
  let U (r : SewingParameters T.edges T.bodyCount) := T.withComponentDomains (T.bodyDomains hT r.2)
  let hU (r : SewingParameters T.edges T.bodyCount) := withComponentDomains_valid hT (T.bodyDomains hT r.2)
  let a := ((U p).affineContract (hU p) p hp).contraction.origin v
  let E := (U q).affinePathCoefficients (hU q) q.1 a
  (finiteCoordinate (T.affineBodyPositiveDomain hT q hq) j - E.2) / E.1

theorem affineBodyCornerPulledCoordinate_puncture (T : DomainTree O) (hT : T.Valid)
    (p q : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e) (hq : SewingPositive q)
    (v : Fin ((((T.withComponentDomains (T.bodyDomains hT p.2)).affineContract
      (withComponentDomains_valid hT (T.bodyDomains hT p.2)) p hp).contraction.tree.edges) + 1))
    (j : Fin T.sewnArity) :
    let A := (T.withComponentDomains (T.bodyDomains hT p.2)).affineContract
      (withComponentDomains_valid hT (T.bodyDomains hT p.2)) p hp
    let m := A.contraction.tree.domain v
    let d := T.affineBodyPositiveDomain hT q hq
    let g := T.affineBodyCornerGauge hT p q hp hq v
    g.invFun (d.puncture j.succ) =
      (outputFrame m).invFun (realBoundaryPoint (T.affineBodyCornerPulledCoordinate hT p q hp hq v j)) := by
  dsimp only
  let U (r : SewingParameters T.edges T.bodyCount) := T.withComponentDomains (T.bodyDomains hT r.2)
  let hU (r : SewingParameters T.edges T.bodyCount) := withComponentDomains_valid hT (T.bodyDomains hT r.2)
  let A := (U p).affineContract (hU p) p hp
  let a := A.contraction.origin v
  let E := (U q).affinePathCoefficients (hU q) q.1 a
  let m := A.contraction.tree.domain v
  let d := T.affineBodyPositiveDomain hT q hq
  let g := T.affineBodyCornerGauge hT p q hp hq v
  let x := T.affineBodyCornerPulledCoordinate hT p q hp hq v j
  have hs : E.1 ≠ 0 := (affinePathScale_pos (U q) (hU q) q.1 hq a).ne'
  have hx : E.1 * x + E.2 = finiteCoordinate d j := by
    change E.1 * ((finiteCoordinate d j - E.2) / E.1) + E.2 = _
    field_simp [hs]
    ring
  let z := (outputFrame m).invFun (realBoundaryPoint x)
  have hz : z ∈ closedDisc := (outputFrame m).mapsTo_closed_inv (realBoundaryPoint_mem_closed x)
  have hd : d.puncture j.succ ∈ closedDisc := sphere_subset_closedBall (d.puncture_mem_discBoundary _)
  have H := T.affineBodyCornerGauge_real hT p q hp hq v x
  change (outputFrame d).toFun (g.toFun z) = realBoundaryPoint (E.1 * x + E.2) at H
  rw [hx, ← outputFrame_input d j] at H
  have h := (outputFrame d).inverse.1.injOn (g.mapsTo_closed hz) hd H
  exact (congrArg g.invFun h.symm).trans (g.inverse.1 hz)

theorem affineBodyCornerGauge_output (T : DomainTree O) (hT : T.Valid)
    (p q : SewingParameters T.edges T.bodyCount) (hp : ∀ e, 0 ≤ p.1 e) (hq : SewingPositive q)
    (v : Fin ((((T.withComponentDomains (T.bodyDomains hT p.2)).affineContract
      (withComponentDomains_valid hT (T.bodyDomains hT p.2)) p hp).contraction.tree.edges) + 1)) :
    let A := (T.withComponentDomains (T.bodyDomains hT p.2)).affineContract
      (withComponentDomains_valid hT (T.bodyDomains hT p.2)) p hp
    (T.affineBodyCornerGauge hT p q hp hq v).invFun ((T.affineBodyPositiveDomain hT q hq).puncture 0) =
      (A.contraction.tree.domain v).puncture 0 := by
  dsimp only
  let U (r : SewingParameters T.edges T.bodyCount) := T.withComponentDomains (T.bodyDomains hT r.2)
  let hU (r : SewingParameters T.edges T.bodyCount) := withComponentDomains_valid hT (T.bodyDomains hT r.2)
  let A := (U p).affineContract (hU p) p hp
  let B := (U q).affineContract (hU q) q (fun e ↦ (hq e).le)
  let a := A.contraction.origin v
  let z := (T.domain a).puncture 0
  have hz : z ∈ closedDisc := sphere_subset_closedBall ((T.domain a).puncture_mem_discBoundary 0)
  have hMark (r : SewingParameters T.edges T.bodyCount) : ((U r).domain a).puncture 0 = z :=
    congrArg (fun θ : ℝ ↦ Complex.exp ((θ : ℂ) * Complex.I))
      (componentBodyChart_angle_anchor (T.domain a) (hT.1 a) _ 0 (Or.inl rfl))
  have he : B.contraction.vertex a = 0 := Fin.ext (by
    have h := (B.contraction.vertex a).isLt
    have e := affineContract_positive_edges (U q) (hU q) q hq
    change B.contraction.tree.edges = 0 at e
    omega)
  have H := B.outputPoint_eq a
  rw [he, hMark q] at H
  have hParent := H.trans (affineBodyPositiveRoot_puncture_zero T hT q hq)
  change (A.gauge a).toFun ((B.gauge a).invFun ((T.affineBodyPositiveDomain hT q hq).puncture 0)) = _
  rw [← hParent, (B.gauge a).inverse.1 hz]
  have hA := A.outputPoint_eq a
  rw [A.contraction.vertex_origin v, hMark p] at hA
  exact hA

end JainFirst.NativeInterface.V2.DomainTree

