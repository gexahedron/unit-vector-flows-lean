module

public import JainFirst.Floer.AffineTreeNeckCoordinate
import all JainFirst.Floer.AffineTreeNeckCoordinate
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.DegeneratingBoundaryAffine
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! The exact neck coordinate relation extends to all finite boundary markers. -/

public noncomputable section

open Complex Function Metric Set TauCeti

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type} (T : DomainTree O) (hT : T.Valid) {b : ℕ}

private theorem outputFrame_ne_one_of_ne_output {n : ℕ} {d : Domain n} {z : ℂ}
    (hz : z ∈ closedDisc) (h₀ : z ≠ d.puncture 0) : (outputFrame d).toFun z ≠ 1 := by
  intro h
  rw [← outputFrame_output d] at h
  exact h₀ ((outputFrame d).inverse.1.injOn hz
    (sphere_subset_closedBall (d.puncture_mem_discBoundary 0)) h)

/-- The positive affine dilation holds on the entire closed source disc with just the
coordinate pole removed. Its additional boundary points include the finite punctures. -/
theorem affineContract_neckCoordinate_closed (p : SewingParameters T.edges b) (hp : ∀ i, 0 ≤ p.1 i)
    (e : Fin T.edges) (he : 0 < p.1 e) {z : ℂ} (hz : z ∈ closedDisc)
    (h₀ : z ≠ (T.domain e.succ).puncture 0) :
    let A := T.affineContract hT p hp
    let C := T.domain e.succ
    let D := T.domain (T.parent e)
    outputHalfPlaneCoordinate D ((A.gauge (T.parent e)).invFun ((A.gauge e.succ).toFun z)) -
      (finiteCoordinate D (T.slot e) : ℂ) =
      (T.edgeDilation hT p.1 e : ℂ) *
        (outputHalfPlaneCoordinate C z - (finiteCoordinate C (T.affineFirstInput hT e.succ) : ℂ)) := by
  intro A C D
  let a := T.affineFirstInput hT e.succ
  let j := T.slot e
  let s := T.edgeDilation hT p.1 e
  let hs := edgeDilation_pos T hT p.1 hp e he
  let B := BoundaryAffine.between s (finiteCoordinate C a) (finiteCoordinate D j) hs
  let w := (outputFrame C).toFun z
  let u := inverseCayley w
  have hW : w ∈ closedDisc := (outputFrame C).mapsTo_closed hz
  have h1 : w ≠ 1 := outputFrame_ne_one_of_ne_output hz h₀
  have hu : 0 ≤ u.im := inverseCayley_im_nonneg hW h1
  have hB := BoundaryAffine.between_gauge_cayley s (finiteCoordinate C a) (finiteCoordinate D j) hs hu
  rw [cayley_inverseCayley h1] at hB
  have hA := T.affineContract_relative_dilation hT p hp e he hz
  change (A.gauge (T.parent e)).invFun ((A.gauge e.succ).toFun z) = (outputFrame D).invFun (B.gauge.toFun w) at hA
  have hU := BoundaryAffine.affine_im (finiteCoordinate C a) (finiteCoordinate D j) s hs.le hu
  rw [hA]
  unfold outputHalfPlaneCoordinate
  change inverseCayley ((outputFrame D).toFun ((outputFrame D).invFun (B.gauge.toFun w))) -
    (finiteCoordinate D j : ℂ) = (s : ℂ) * (u - (finiteCoordinate C a : ℂ))
  rw [(outputFrame D).inverse.2 (B.gauge.mapsTo_closed hW), hB, inverseCayley_cayley hU, add_sub_cancel_left]

/-- The same distance identity is valid at finite marked values of the actual parent. -/
theorem affineContract_neckDistance_of_ne_output (p : SewingParameters T.edges b) (hp : ∀ i, 0 ≤ p.1 i)
    (e : Fin T.edges) (he : 0 < p.1 e) :
    let A := T.affineContract hT p hp
    let C := T.domain e.succ
    let D := T.domain (T.parent e)
    ∀ y ∈ closedDisc, y ≠ (A.contraction.tree.domain (A.contraction.vertex e.succ)).puncture 0 →
      ‖outputHalfPlaneCoordinate D ((A.gauge (T.parent e)).invFun y) - (finiteCoordinate D (T.slot e) : ℂ)‖ =
      T.edgeDilation hT p.1 e *
        ‖outputHalfPlaneCoordinate C ((A.gauge e.succ).invFun y) -
          (finiteCoordinate C (T.affineFirstInput hT e.succ) : ℂ)‖ := by
  intro A C D y hy h₀
  let F := A.gauge e.succ
  have hF : F.invFun y ∈ closedDisc := F.symm.mapsTo_closed hy
  have hP : F.invFun y ≠ C.puncture 0 := by
    intro h
    have ht := congrArg F.toFun h
    rw [F.inverse.2 hy, A.outputPoint_eq e.succ] at ht
    exact h₀ ht
  have ht := T.affineContract_neckCoordinate_closed hT p hp e he hF hP
  change outputHalfPlaneCoordinate D ((A.gauge (T.parent e)).invFun (F.toFun (F.invFun y))) -
    (finiteCoordinate D (T.slot e) : ℂ) = _ at ht
  rw [F.inverse.2 hy] at ht
  rw [ht, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (edgeDilation_pos T hT p.1 hp e he)]

end JainFirst.NativeInterface.V2.DomainTree

