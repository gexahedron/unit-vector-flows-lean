module

public import JainFirst.NativeInterface.V2.AffineRootGauge
public import JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffineRootGauge
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.SubsetContraction
import all JainFirst.NativeInterface.V2.EdgeContraction
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Polygon

/-!
The original representative of each actual partial-corner fibre retains its
own half-plane coordinate. Its contraction gauge is the rotation between the
original and fibre output frames.
-/

open Complex Set

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer EdgeContraction MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

private theorem affineBounded_origin_frame (fuel : ℕ) (T : DomainTree O) (hT : T.Valid)
    (p : Fin T.edges → ℝ) (hp : ∀ e, 0 ≤ p e) (hF : T.edges ≤ fuel) :
    let A := affineBounded fuel T hT p hp hF
    ∀ w : Fin (A.contraction.tree.edges + 1), ∀ z : ℂ,
      (outputFrame (A.contraction.tree.domain w)).toFun ((A.gauge (A.contraction.origin w)).toFun z) =
        (outputFrame (T.domain (A.contraction.origin w))).toFun z := by
  dsimp only
  induction fuel generalizing T with
  | zero =>
    rw [affineBounded]
    intros
    rfl
  | succ fuel ih =>
    classical
    by_cases hall : ∀ e, p e = 0
    · rw [affineBounded, dite_eq_left hall]
      intros
      rfl
    · rw [affineBounded, dite_eq_right hall]
      let a := greatestSewn T p hall
      let r := oneNodeScale (p a)
      have hr : 0 < r := oneNodeScale_pos (greatestSewn_pos T p hp hall)
      have hr' : r < 1 / 2 := (oneNodeScale_lt _).trans (by norm_num)
      let A := singleAffineContraction T hT a r hr hr'
      let U := A.contraction.tree
      let q (e : Fin U.edges) := p (A.contraction.retained e).val
      have hq (e : Fin U.edges) : 0 ≤ q e := hp _
      have hFuel : U.edges ≤ fuel := by
        change T.edges - 1 ≤ fuel
        omega
      let B := affineBounded fuel U A.contraction.valid q hq hFuel
      intro w z
      let v := B.contraction.origin w
      let u := A.contraction.origin v
      change (outputFrame (B.contraction.tree.domain w)).toFun
          ((B.gauge (A.contraction.vertex u)).toFun ((A.gauge u).toFun z)) = (outputFrame (T.domain u)).toFun z
      have hv : A.contraction.vertex u = v := A.contraction.vertex_origin v
      rw [hv]
      have hB := ih U A.contraction.valid q hq hFuel w ((A.gauge u).toFun z)
      change (outputFrame (B.contraction.tree.domain w)).toFun ((B.gauge v).toFun ((A.gauge u).toFun z)) =
        (outputFrame (U.domain v)).toFun ((A.gauge u).toFun z) at hB
      rw [hB]
      have hu : u ≠ a.succ := (retainedVertices a v).property
      have hA := single_frame hT a r hr hr' u hu z
      change (outputFrame (U.domain (A.contraction.vertex u))).toFun ((A.gauge u).toFun z) = _ at hA
      rwa [hv] at hA

/-- The origin of each actual contracted fibre retains its original
half-plane coordinate under the actual affine rescaling. -/
theorem affineContract_origin_frame (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) :
    let A := T.affineContract hT p hp
    ∀ w : Fin (A.contraction.tree.edges + 1), ∀ z : ℂ,
      (outputFrame (A.contraction.tree.domain w)).toFun ((A.gauge (A.contraction.origin w)).toFun z) =
        (outputFrame (T.domain (A.contraction.origin w))).toFun z :=
  affineBounded_origin_frame T.edges T hT p.1 hp le_rfl

/-- On the closed disc this gauge is exactly the change between the two
output rotations. -/
theorem affineContract_origin_gauge (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e) :
    let A := T.affineContract hT p hp
    ∀ w : Fin (A.contraction.tree.edges + 1),
      EqOn (A.gauge (A.contraction.origin w)).toFun
        ((outputFrame (A.contraction.tree.domain w)).invFun ∘
          (outputFrame (T.domain (A.contraction.origin w))).toFun) closedDisc := by
  let A := T.affineContract hT p hp
  dsimp only
  intro w z hz
  let f := outputFrame (A.contraction.tree.domain w)
  let g := A.gauge (A.contraction.origin w)
  have h := congrArg f.invFun (affineContract_origin_frame T hT p hp w z)
  change f.invFun (f.toFun (g.toFun z)) = _ at h
  rwa [f.inverse.1 (g.mapsTo_closed hz)] at h

end JainFirst.NativeInterface.V2.DomainTree
