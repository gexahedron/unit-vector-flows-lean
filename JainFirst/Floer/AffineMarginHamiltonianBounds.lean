module

public import JainFirst.Floer.AffineNeckHamiltonian
public import JainFirst.NativeInterface.V2.AffineSpliceMargin
import all JainFirst.Floer.AffineNeckHamiltonian
import all JainFirst.NativeInterface.V2.AffineSpliceCuts
import all JainFirst.NativeInterface.V2.AffineSpliceMargin
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.MarkedAffineSplice

/-! Quantitative plateau bounds on the two actual strict-margin splice cuts. -/

public noncomputable section

open Complex Function Metric Set TauCeti

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer

variable {p c : ℕ}

theorem norm_rootNodeCoordinate_le (d : Domain p) (a : Fin p) (r : ℝ) (hr : 0 < r) (z : ℂ) :
    ‖outputHalfPlaneCoordinate d z - (finiteCoordinate d a : ℂ)‖ ≤
      ‖rootOffset d a r ((outputFrame d).toFun z)‖ + innerRadius d a r := by
  let w := outputHalfPlaneCoordinate d z
  let x : ℂ := (cutCenter d a r : ℂ)
  have h := norm_add_le (w - x) (x - (finiteCoordinate d a : ℂ))
  rw [sub_add_sub_cancel] at h
  have hx : ‖x - (finiteCoordinate d a : ℂ)‖ = innerRadius d a r := by
    change ‖(cutCenter d a r : ℂ) - (finiteCoordinate d a : ℂ)‖ = _
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, cutCenter, add_sub_cancel_left,
      abs_of_pos (mul_pos hr (inputGap_pos d a)), innerRadius]
  rw [hx] at h
  exact h

theorem outputFrame_relativeChildGauge (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) {z : ℂ} (hz : z ∈ closedDisc) :
    (outputFrame d).toFun ((affineRelativeChildGauge d e a hc r hr).toFun z) =
      (childGauge d e a hc r hr).toFun z :=
  (outputFrame d).inverse.2 ((childGauge d e a hc r hr).mapsTo_closed hz)

private theorem rootOffset_childGauge (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) {z : ℂ} (hz : z ∈ e.surface) :
    rootOffset d a r ((childGauge d e a hc r hr).toFun z) =
      signedChildUpper d e a hc r z - (cutCenter d a r : ℂ) := by
  rw [← signedChildEmbed_eq_childGauge d e a hc r hr hz, rootOffset, signedChildEmbed,
    inverseCayley_cayley (signedChildUpper_im_nonneg d e a hc r hr hz)]

private theorem inverseCayley_childGauge_mark (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (i : Fin c) :
    inverseCayley ((childGauge d e a hc r hr).toFun (e.puncture i.succ)) =
      ((childAffine d e a hc r hr).apply (finiteCoordinate e i) : ℂ) := by
  change inverseCayley ((childAffine d e a hc r hr).gauge.toFun
    ((outputFrame e).toFun (e.puncture i.succ))) = _
  rw [outputFrame_input, BoundaryAffine.gauge_real]
  exact inverseCayley_cayley (by rw [ofReal_im])

private theorem childOffset_difference (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (i : Fin c) {z : ℂ} (hz : z ∈ e.surface) :
    rootOffset d a r ((childGauge d e a hc r hr).toFun z) -
      rootOffset d a r ((childGauge d e a hc r hr).toFun (e.puncture i.succ)) =
      ((childAffine d e a hc r hr).scale : ℂ) * (outputHalfPlaneCoordinate e z - (finiteCoordinate e i : ℂ)) := by
  let A := childAffine d e a hc r hr
  rw [rootOffset_childGauge d e a hc r hr hz, rootOffset, inverseCayley_childGauge_mark,
    signedChildUpper, coordinateChildPoint, ← childAffine_scale_eq_coordinateDilation d e a hc r hr]
  have hA : A.offset = finiteCoordinate d a - A.scale * finiteCoordinate e ⟨0,hc⟩ := rfl
  change _ - (((A.apply (finiteCoordinate e i) : ℝ) : ℂ) - _) = _
  rw [BoundaryAffine.apply, hA]
  push_cast
  ring

/-- The inverse image of the repaired root cut avoids a fixed cap at every
child input. The size in the original child frame is independent of the scale. -/
theorem childInputMargin_lt_of_rootCut (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) (i : Fin c) {z : ℂ} (hz : z ∈ e.surface)
    (hcut : innerRadiusWithMargin d a r < ‖rootOffset d a r ((childGauge d e a hc r hr).toFun z)‖) :
    childInputMargin d e a hc < ‖outputHalfPlaneCoordinate e z - (finiteCoordinate e i : ℂ)‖ := by
  let A := childAffine d e a hc r hr
  let w := rootOffset d a r ((childGauge d e a hc r hr).toFun z)
  let x := rootOffset d a r ((childGauge d e a hc r hr).toFun (e.puncture i.succ))
  have h := norm_add_le (w - x) x
  have hdiff : w - x = (A.scale : ℂ) * (outputHalfPlaneCoordinate e z - (finiteCoordinate e i : ℂ)) :=
    childOffset_difference d e a hc r hr i hz
  rw [sub_add_cancel, hdiff, norm_mul, norm_real, Real.norm_eq_abs, abs_of_pos A.scale_pos] at h
  by_contra! hsmall
  have hM : A.scale * childInputMargin d e a hc = r * coordinatePadding (finiteCoordinate d) a :=
    childAffine_scale_mul_inputMargin d e a hc r hr
  have hx : ‖x‖ ≤ innerRadius d a r := child_mark_inside d e a hc r hr i
  have hmul := mul_le_mul_of_nonneg_left hsmall A.scale_pos.le
  change innerRadius d a r + r * coordinatePadding (finiteCoordinate d) a < ‖w‖ at hcut
  linarith only [h, hM, hx, hmul, hcut]

/-- The actual outer cut stays within this radius of the root node. -/
theorem rootNodeCoordinate_lt_of_childCut (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) {z : ℂ} (hz : z ∈ childCut d e a hc r hr) :
    ‖outputHalfPlaneCoordinate d ((affineRelativeChildGauge d e a hc r hr).toFun z) -
      (finiteCoordinate d a : ℂ)‖ < outerRadius d a r + innerRadius d a r := by
  have h := norm_rootNodeCoordinate_le d a r hr ((affineRelativeChildGauge d e a hc r hr).toFun z)
  rw [outputFrame_relativeChildGauge d e a hc r hr hz.1.1] at h
  exact h.trans_lt (add_lt_add_left hz.2 _)

end JainFirst.NativeInterface.V2.MarkedAffineSplice
