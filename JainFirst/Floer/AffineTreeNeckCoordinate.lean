module

public import JainFirst.Floer.AffineTreeNeckHamiltonian
public import JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.AffineTreeNeckHamiltonian
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.DegeneratingBoundaryAffine

/-! Exact centered coordinates and separated caps in the original frames of the affine tree. -/

public noncomputable section

open Complex Function Metric Set TauCeti

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

namespace DomainTree

variable {O : Type} (T : DomainTree O) (hT : T.Valid) {b : ℕ}

/-- The exact relative coordinate of a positive original edge, centered at the
node in the original parent frame and at the first input in the child frame. -/
theorem affineContract_neckCoordinate (p : SewingParameters T.edges b) (hp : ∀ i, 0 ≤ p.1 i)
    (e : Fin T.edges) (he : 0 < p.1 e) {z : ℂ} (hz : z ∈ (T.domain e.succ).surface) :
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
  have hW : w ∈ closedDisc ∧ w ≠ 1 := outputFrame_on_surface hz
  have hu : 0 ≤ u.im := inverseCayley_im_nonneg hW.1 hW.2
  have hB := BoundaryAffine.between_gauge_cayley s (finiteCoordinate C a) (finiteCoordinate D j) hs hu
  rw [cayley_inverseCayley hW.2] at hB
  have hA := T.affineContract_relative_dilation hT p hp e he hz.1
  change (A.gauge (T.parent e)).invFun ((A.gauge e.succ).toFun z) = (outputFrame D).invFun (B.gauge.toFun w) at hA
  have hU := BoundaryAffine.affine_im (finiteCoordinate C a) (finiteCoordinate D j) s hs.le hu
  rw [hA]
  unfold outputHalfPlaneCoordinate
  change inverseCayley ((outputFrame D).toFun ((outputFrame D).invFun (B.gauge.toFun w))) -
    (finiteCoordinate D j : ℂ) = (s : ℂ) * (u - (finiteCoordinate C a : ℂ))
  rw [(outputFrame D).inverse.2 (B.gauge.mapsTo_closed hW.1), hB, inverseCayley_cayley hU, add_sub_cancel_left]

/-- In the actual common parent coordinates, the two distances from the
aligned input centers differ by the exact affine dilation. -/
theorem affineContract_neckCoordinate_on_fibre (p : SewingParameters T.edges b) (hp : ∀ i, 0 ≤ p.1 i)
    (e : Fin T.edges) (he : 0 < p.1 e) :
    let A := T.affineContract hT p hp
    let C := T.domain e.succ
    let D := T.domain (T.parent e)
    ∀ y ∈ (A.contraction.tree.domain (A.contraction.vertex e.succ)).surface,
      ‖outputHalfPlaneCoordinate D ((A.gauge (T.parent e)).invFun y) - (finiteCoordinate D (T.slot e) : ℂ)‖ =
      T.edgeDilation hT p.1 e *
        ‖outputHalfPlaneCoordinate C ((A.gauge e.succ).invFun y) -
          (finiteCoordinate C (T.affineFirstInput hT e.succ) : ℂ)‖ := by
  intro A C D y hy
  let G := A.gauge e.succ
  have hz : G.invFun y ∈ C.surface := T.affineContract_inverse_maps_surface hT p hp e.succ hy
  have h := T.affineContract_neckCoordinate hT p hp e he hz
  dsimp only at h
  rw [show (A.gauge e.succ).toFun (G.invFun y) = y from G.inverse.2 hy.1] at h
  rw [h, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos (edgeDilation_pos T hT p.1 hp e he)]

end DomainTree

namespace MarkedAffineSplice.AffineEndRadii

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

/-- Every incoming cap lies strictly inside the radius used for the outgoing chart. -/
theorem inputCap_within_outputRadius (i : Fin n) {w : ℂ}
    (h : ‖w - (finiteCoordinate d i : ℂ)‖ ≤ R.input i) :
    ‖w - (affineOutputAnchor d hn : ℂ)‖ < R.output := by
  have ht := norm_add_le (w - (finiteCoordinate d i : ℂ))
    ((finiteCoordinate d i : ℂ) - (affineOutputAnchor d hn : ℂ))
  rw [sub_add_sub_cancel] at ht
  linarith [R.output_wide i, R.input_pos i]

/-- The output exterior is outside every doubled input cap. -/
theorem outputExterior_away_inputCaps (i : Fin n) {w : ℂ}
    (h : R.output ≤ ‖w - (affineOutputAnchor d hn : ℂ)‖) :
    2 * R.input i < ‖w - (finiteCoordinate d i : ℂ)‖ := by
  have ht := norm_add_le (w - (finiteCoordinate d i : ℂ))
    ((finiteCoordinate d i : ℂ) - (affineOutputAnchor d hn : ℂ))
  rw [sub_add_sub_cancel] at ht
  linarith [R.output_wide i]

/-- Two distinct input caps are disjoint in the finite half-plane coordinate. -/
theorem inputCaps_disjoint {i j : Fin n} (hij : i ≠ j) {w : ℂ}
    (hi : ‖w - (finiteCoordinate d i : ℂ)‖ ≤ R.input i)
    (hj : ‖w - (finiteCoordinate d j : ℂ)‖ ≤ R.input j) : False := by
  have ht := norm_add_le ((finiteCoordinate d i : ℂ) - w) (w - (finiteCoordinate d j : ℂ))
  rw [sub_add_sub_cancel, norm_sub_rev (finiteCoordinate d i : ℂ) w] at ht
  linarith [R.input_separated i j hij, R.input_pos i, R.input_pos j]

end MarkedAffineSplice.AffineEndRadii

end JainFirst.NativeInterface.V2
