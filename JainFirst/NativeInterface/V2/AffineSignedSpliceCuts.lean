module

public import JainFirst.NativeInterface.V2.AffineRawSplice
import all JainFirst.NativeInterface.V2.AffineRawSplice
import all JainFirst.NativeInterface.V2.AffineSpliceCuts
import all JainFirst.NativeInterface.V2.AffineSpliceLimits
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.TriangleGauge
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
Signed cut charts of an arbitrary marked splice. Their positive slices are
the actual affine cuts, their zero slices are the complete original surfaces,
and the same strict tests define open regions when the component angles move.
-/

open Complex Function Set TauCeti
open scoped ContDiff Topology

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer DomainTree

set_option backward.isDefEq.respectTransparency false

variable {p c : ℕ}

/-- The finite upper-half-plane coordinate of the original source point. -/
def outputHalfPlaneCoordinate (d : Domain p) (z : ℂ) : ℂ := inverseCayley ((outputFrame d).toFun z)

theorem outputHalfPlaneCoordinate_im_nonneg (d : Domain p) {z : ℂ} (hz : z ∈ d.surface) :
    0 ≤ (outputHalfPlaneCoordinate d z).im := by
  obtain ⟨hw, hne⟩ := outputFrame_on_surface hz
  exact inverseCayley_im_nonneg hw hne

theorem outputHalfPlaneCoordinate_ne_mark (d : Domain p) {z : ℂ} (hz : z ∈ d.surface) (a : Fin p) :
    outputHalfPlaneCoordinate d z ≠ (finiteCoordinate d a : ℂ) := by
  intro he
  have h := congrArg cayley he
  rw [outputHalfPlaneCoordinate, cayley_inverseCayley (outputFrame_on_surface hz).2] at h
  exact outputFrame_away_mark hz a h

theorem contDiff_finiteCoordinates {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {d : E → Domain p}
    (hd : ContDiff ℝ ∞ (fun u ↦ (d u).angle)) : ContDiff ℝ ∞ (fun u ↦ finiteCoordinate (d u)) := by
  apply contDiff_iff_contDiffAt.mpr
  intro u
  exact contDiffAt_pi.mpr (contDiffAt_finiteCoordinate hd.contDiffAt)

section Smooth

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

theorem contDiffAt_outputFrame_map {d : E → Domain p} {z : E → ℂ}
    (h : ContDiffAt ℝ ∞ (fun u ↦ (d u).angle) x) (hz : ContDiffAt ℝ ∞ z x) :
    ContDiffAt ℝ ∞ (fun u ↦ (outputFrame (d u)).toFun (z u)) x := by
  have hθ : ContDiffAt ℝ ∞ (fun u ↦ (d u).angle 0) x := contDiffAt_pi.mp h 0
  have hphase : ContDiffAt ℝ ∞ (fun u ↦ (d u).puncture 0) x :=
    (Complex.contDiff_exp (𝕜 := ℝ)).contDiffAt.comp x
      ((Complex.ofRealCLM.contDiff.contDiffAt.comp x hθ).mul contDiffAt_const)
  have h0 : (d x).puncture 0 ≠ 0 := by
    change Complex.exp _ ≠ 0
    exact Complex.exp_ne_zero _
  simp only [outputFrame_toFun_eq]
  exact (hphase.inv h0).mul hz

theorem contDiffAt_outputHalfPlaneCoordinate {d : E → Domain p} {z : E → ℂ}
    (h : ContDiffAt ℝ ∞ (fun u ↦ (d u).angle) x) (hz : ContDiffAt ℝ ∞ z x)
    (hS : z x ∈ (d x).surface) : ContDiffAt ℝ ∞ (fun u ↦ outputHalfPlaneCoordinate (d u) (z u)) x :=
  (contDiffAt_inverseCayley (outputFrame_on_surface hS).2).comp x (contDiffAt_outputFrame_map h hz)

theorem contDiffAt_coordinateInnerRadius {xs : E → Fin p → ℝ} {r : E → ℝ}
    (hx : ContDiffAt ℝ ∞ xs x) (hr : ContDiffAt ℝ ∞ r x) (a : Fin p) :
    ContDiffAt ℝ ∞ (fun u ↦ coordinateInnerRadius (xs u) a (r u)) x :=
  hr.mul (contDiffAt_coordinateGap hx a)

theorem contDiffAt_coordinateCutCenter {xs : E → Fin p → ℝ} {r : E → ℝ}
    (hx : ContDiffAt ℝ ∞ xs x) (hr : ContDiffAt ℝ ∞ r x) (a : Fin p) :
    ContDiffAt ℝ ∞ (fun u ↦ coordinateCutCenter (xs u) a (r u)) x :=
  (contDiffAt_pi.mp hx a).add (contDiffAt_coordinateInnerRadius hx hr a)

theorem contDiffAt_coordinateOuterRadius {xs : E → Fin p → ℝ} {r : E → ℝ}
    (hx : ContDiffAt ℝ ∞ xs x) (hr : ContDiffAt ℝ ∞ r x) (a : Fin p)
    (hden : coordinatePreviousGap (xs x) a + coordinateGap (xs x) a ≠ 0) :
    ContDiffAt ℝ ∞ (fun u ↦ coordinateOuterRadius (xs u) a (r u)) x :=
  (contDiffAt_coordinateInnerRadius hx hr a).add (contDiffAt_coordinatePadding hx a hden)

theorem contDiffAt_coordinateChildPoint {xs : E → Fin p → ℝ} {ys : E → Fin c → ℝ}
    {r : E → ℝ} {w : E → ℂ} (hx : ContDiffAt ℝ ∞ xs x) (hy : ContDiffAt ℝ ∞ ys x)
    (hr : ContDiffAt ℝ ∞ r x) (hw : ContDiffAt ℝ ∞ w x) (a : Fin p) (hc : 1 ≤ c)
    (hden : coordinateGap (xs x) a + coordinateWidth (ys x) hc ≠ 0) :
    ContDiffAt ℝ ∞ (fun u ↦ coordinateChildPoint (xs u) (ys u) a hc (r u) (w u)) x := by
  have hi := ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_pi.mp hx a)
  have hj := ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_pi.mp hy ⟨0, hc⟩)
  have hs := ofRealCLM.contDiff.contDiffAt.comp x (contDiffAt_coordinateDilation hx hy hr a hc hden)
  exact hi.add (hs.mul (hw.sub hj))

end Smooth

/-- The child coordinate before the final Cayley map, with signed scale. -/
def signedChildUpper (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c) (r : ℝ) (z : ℂ) : ℂ :=
  coordinateChildPoint (finiteCoordinate d) (finiteCoordinate e) a hc r (outputHalfPlaneCoordinate e z)

/-- The actual affine child embedding extended across a zero scale. -/
def signedChildEmbed (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c) (r : ℝ) (z : ℂ) : ℂ :=
  cayley (signedChildUpper d e a hc r z)

/-- The signed child cut, with the genuine pole excluded. -/
def signedChildCut (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c) (r : ℝ) : Set ℂ :=
  {z | z ∈ e.surface ∧ ‖signedChildUpper d e a hc r z - (cutCenter d a r : ℂ)‖ < outerRadius d a r ∧
    signedChildUpper d e a hc r z + I ≠ 0}

private theorem signedChildUpper_im_nonneg (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) {z : ℂ} (hz : z ∈ e.surface) : 0 ≤ (signedChildUpper d e a hc r z).im := by
  have h := outputHalfPlaneCoordinate_im_nonneg e hz
  have hδ : 0 ≤ coordinateDilation (finiteCoordinate d) (finiteCoordinate e) a hc r := by
    rw [← childAffine_scale_eq_coordinateDilation d e a hc r hr]
    exact (childAffine d e a hc r hr).scale_pos.le
  simpa only [signedChildUpper, coordinateChildPoint, add_im, mul_im, sub_im, ofReal_im, ofReal_re,
    sub_zero, zero_mul, add_zero, zero_add] using mul_nonneg hδ h

theorem signedChildEmbed_eq_childGauge (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) {z : ℂ} (hz : z ∈ e.surface) :
    signedChildEmbed d e a hc r z = (childGauge d e a hc r hr).toFun z := by
  let F := childAffine d e a hc r hr
  let w := outputHalfPlaneCoordinate e z
  have hw : 0 ≤ w.im := outputHalfPlaneCoordinate_im_nonneg e hz
  have he : cayley w = (outputFrame e).toFun z :=
    cayley_inverseCayley (outputFrame_on_surface hz).2
  change cayley (signedChildUpper d e a hc r z) = F.gauge.toFun ((outputFrame e).toFun z)
  rw [← he, F.gauge_cayley hw]
  congr 1
  change (finiteCoordinate d a : ℂ) + (coordinateDilation (finiteCoordinate d) (finiteCoordinate e) a hc r : ℂ) *
    (w - (finiteCoordinate e ⟨0, hc⟩ : ℂ)) = (F.scale : ℂ) * w + (F.offset : ℂ)
  rw [← childAffine_scale_eq_coordinateDilation d e a hc r hr]
  have hoff : F.offset = finiteCoordinate d a - F.scale * finiteCoordinate e ⟨0, hc⟩ := rfl
  change _ = _ + (F.offset : ℂ)
  rw [hoff]
  push_cast
  ring

theorem signedChildCut_eq_childCut (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c)
    (r : ℝ) (hr : 0 < r) : signedChildCut d e a hc r = childCut d e a hc r hr := by
  ext z
  constructor
  · rintro ⟨hz, hcut, _⟩
    refine ⟨hz, ?_⟩
    change ‖inverseCayley ((childGauge d e a hc r hr).toFun z) - (cutCenter d a r : ℂ)‖ < outerRadius d a r
    rw [← signedChildEmbed_eq_childGauge d e a hc r hr hz, signedChildEmbed,
      inverseCayley_cayley (signedChildUpper_im_nonneg d e a hc r hr hz)]
    exact hcut
  · rintro ⟨hz, hcut⟩
    have hW := signedChildUpper_im_nonneg d e a hc r hr hz
    refine ⟨hz, ?_, add_I_ne_zero_of_im_nonneg hW⟩
    change ‖inverseCayley ((childGauge d e a hc r hr).toFun z) - (cutCenter d a r : ℂ)‖ < outerRadius d a r at hcut
    rwa [← signedChildEmbed_eq_childGauge d e a hc r hr hz, signedChildEmbed, inverseCayley_cayley hW] at hcut

theorem parentCut_zero (d : Domain p) (a : Fin p) : parentCut d a 0 = d.surface := by
  ext z
  constructor
  · exact fun hz ↦ hz.1
  · intro hz
    refine ⟨hz, ?_⟩
    have h := norm_pos_iff.mpr (sub_ne_zero.mpr (outputHalfPlaneCoordinate_ne_mark d hz a))
    simpa only [innerRadius, rootOffset, cutCenter, zero_mul, add_zero, outputHalfPlaneCoordinate] using h

theorem signedChildCut_zero (d : Domain p) (e : Domain c) (a : Fin p) (hc : 1 ≤ c) :
    signedChildCut d e a hc 0 = e.surface := by
  ext z
  constructor
  · exact fun hz ↦ hz.1
  · intro hz
    refine ⟨hz, ?_, ?_⟩
    · simpa only [signedChildUpper, coordinateChildPoint_zero, cutCenter, innerRadius, outerRadius,
        zero_mul, add_zero, zero_add, sub_self, norm_zero] using padding_pos d a
    · simp only [signedChildUpper, coordinateChildPoint_zero]
      exact add_I_ne_zero_of_im_nonneg (by simp)

section MovingCuts

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

private theorem movingCutCenter_contDiff {d : E → Domain p} {r : E → ℝ}
    (hd : ContDiff ℝ ∞ (fun u ↦ (d u).angle)) (hr : ContDiff ℝ ∞ r) (a : Fin p) :
    ContDiff ℝ ∞ (fun u ↦ cutCenter (d u) a (r u)) := by
  simp only [cutCenter_eq_coordinateCutCenter]
  exact contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_coordinateCutCenter
    (contDiff_finiteCoordinates hd).contDiffAt hr.contDiffAt a

private theorem movingOuterRadius_contDiff {d : E → Domain p} {r : E → ℝ}
    (hd : ContDiff ℝ ∞ (fun u ↦ (d u).angle)) (hr : ContDiff ℝ ∞ r) (a : Fin p) :
    ContDiff ℝ ∞ (fun u ↦ outerRadius (d u) a (r u)) := by
  simp only [outerRadius_eq_coordinateOuterRadius]
  apply contDiff_iff_contDiffAt.mpr
  intro x
  apply contDiffAt_coordinateOuterRadius (contDiff_finiteCoordinates hd).contDiffAt hr.contDiffAt a
  rw [← previousGap_eq_coordinatePreviousGap, ← inputGap_eq_coordinateGap]
  exact (add_pos (previousGap_pos (d x) a) (inputGap_pos (d x) a)).ne'

theorem contDiffAt_signedChildUpper {d : E → Domain p} {e : E → Domain c} {r : E → ℝ} {z : E → ℂ}
    {x : E} (hd : ContDiffAt ℝ ∞ (fun u ↦ (d u).angle) x) (he : ContDiffAt ℝ ∞ (fun u ↦ (e u).angle) x)
    (hr : ContDiffAt ℝ ∞ r x) (hz : ContDiffAt ℝ ∞ z x) (hS : z x ∈ (e x).surface)
    (a : Fin p) (hc : 1 ≤ c) : ContDiffAt ℝ ∞ (fun u ↦ signedChildUpper (d u) (e u) a hc (r u) (z u)) x := by
  apply contDiffAt_coordinateChildPoint (contDiffAt_pi.mpr (contDiffAt_finiteCoordinate hd))
    (contDiffAt_pi.mpr (contDiffAt_finiteCoordinate he)) hr (contDiffAt_outputHalfPlaneCoordinate he hz hS) a hc
  rw [← inputGap_eq_coordinateGap, ← inputWidth_eq_coordinateWidth]
  exact (add_pos_of_pos_of_nonneg (inputGap_pos (d x) a) (inputWidth_nonneg (e x) hc)).ne'

theorem contDiffAt_signedChildEmbed {d : E → Domain p} {e : E → Domain c} {r : E → ℝ} {z : E → ℂ}
    {x : E} (hd : ContDiffAt ℝ ∞ (fun u ↦ (d u).angle) x) (he : ContDiffAt ℝ ∞ (fun u ↦ (e u).angle) x)
    (hr : ContDiffAt ℝ ∞ r x) (hz : ContDiffAt ℝ ∞ z x) (hS : z x ∈ (e x).surface)
    (a : Fin p) (hc : 1 ≤ c) (hden : signedChildUpper (d x) (e x) a hc (r x) (z x) + I ≠ 0) :
    ContDiffAt ℝ ∞ (fun u ↦ signedChildEmbed (d u) (e u) a hc (r u) (z u)) x :=
  (contDiffAt_cayley hden).comp x (contDiffAt_signedChildUpper hd he hr hz hS a hc)

/-- The signed parent cut is open in the total moving punctured surface. -/
theorem isOpen_parentCut_moving (d : E → Domain p) (r : E → ℝ) (a : Fin p)
    (hd : ContDiff ℝ ∞ (fun u ↦ (d u).angle)) (hr : ContDiff ℝ ∞ r) :
    IsOpen {w : {q : E × ℂ | q.2 ∈ (d q.1).surface} | w.val.2 ∈ parentCut (d w.val.1) a (r w.val.1)} := by
  let S := {q : E × ℂ | q.2 ∈ (d q.1).surface}
  let d₁ (w : S) := d w.val.1
  let r₁ (w : S) := r w.val.1
  have hP : Continuous (fun w : S ↦ w.val.1) := continuous_fst.comp continuous_subtype_val
  have hU : Continuous (fun w : S ↦ outputHalfPlaneCoordinate (d₁ w) w.val.2) := by
    refine continuous_iff_continuousAt.mpr fun q ↦ ?_
    have h : ContDiffAt ℝ ∞ (fun w : E × ℂ ↦ outputHalfPlaneCoordinate (d w.1) w.2) q.val :=
      contDiffAt_outputHalfPlaneCoordinate ((hd.comp contDiff_fst).contDiffAt) contDiff_snd.contDiffAt q.property
    exact h.continuousAt.comp (x := q) continuous_subtype_val.continuousAt
  have hI : ContDiff ℝ ∞ (fun u ↦ innerRadius (d u) a (r u)) := by
    simp only [innerRadius_eq_coordinateInnerRadius]
    exact contDiff_iff_contDiffAt.mpr fun _ ↦ contDiffAt_coordinateInnerRadius
      (contDiff_finiteCoordinates hd).contDiffAt hr.contDiffAt a
  have hC : Continuous (fun w : S ↦ (cutCenter (d₁ w) a (r₁ w) : ℂ)) :=
    continuous_ofReal.comp ((movingCutCenter_contDiff hd hr a).continuous.comp hP)
  have heq : {w : S | w.val.2 ∈ parentCut (d₁ w) a (r₁ w)} =
      {w : S | innerRadius (d₁ w) a (r₁ w) < ‖outputHalfPlaneCoordinate (d₁ w) w.val.2 - (cutCenter (d₁ w) a (r₁ w) : ℂ)‖} := by
    ext w
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨w.property, h⟩⟩
  change IsOpen {w : S | w.val.2 ∈ parentCut (d₁ w) a (r₁ w)}
  rw [heq]
  exact isOpen_lt (hI.continuous.comp hP) (hU.sub hC).norm

/-- The signed child cut is open in the total moving punctured surface. -/
theorem isOpen_signedChildCut_moving (d : E → Domain p) (e : E → Domain c) (r : E → ℝ)
    (a : Fin p) (hc : 1 ≤ c) (hd : ContDiff ℝ ∞ (fun u ↦ (d u).angle))
    (he : ContDiff ℝ ∞ (fun u ↦ (e u).angle)) (hr : ContDiff ℝ ∞ r) :
    IsOpen {w : {q : E × ℂ | q.2 ∈ (e q.1).surface} |
      w.val.2 ∈ signedChildCut (d w.val.1) (e w.val.1) a hc (r w.val.1)} := by
  let S := {q : E × ℂ | q.2 ∈ (e q.1).surface}
  let F (w : S) := signedChildUpper (d w.val.1) (e w.val.1) a hc (r w.val.1) w.val.2
  let C (w : S) := (cutCenter (d w.val.1) a (r w.val.1) : ℂ)
  let R (w : S) := outerRadius (d w.val.1) a (r w.val.1)
  have hP : Continuous (fun w : S ↦ w.val.1) := continuous_fst.comp continuous_subtype_val
  have hF : Continuous F := by
    refine continuous_iff_continuousAt.mpr fun q ↦ ?_
    have h : ContDiffAt ℝ ∞ (fun w : E × ℂ ↦ signedChildUpper (d w.1) (e w.1) a hc (r w.1) w.2) q.val :=
      contDiffAt_signedChildUpper ((hd.comp contDiff_fst).contDiffAt) ((he.comp contDiff_fst).contDiffAt)
        ((hr.comp contDiff_fst).contDiffAt) contDiff_snd.contDiffAt q.property a hc
    exact h.continuousAt.comp (x := q) continuous_subtype_val.continuousAt
  have hC : Continuous C := continuous_ofReal.comp ((movingCutCenter_contDiff hd hr a).continuous.comp hP)
  have hR : Continuous R := (movingOuterRadius_contDiff hd hr a).continuous.comp hP
  have heq : {w : S | w.val.2 ∈ signedChildCut (d w.val.1) (e w.val.1) a hc (r w.val.1)} =
      {w : S | ‖F w - C w‖ < R w} ∩ {w : S | F w + I ≠ 0} := by
    ext w
    exact ⟨fun h ↦ h.2, fun h ↦ ⟨w.property, h.1, h.2⟩⟩
  change IsOpen {w : S | w.val.2 ∈ signedChildCut (d w.val.1) (e w.val.1) a hc (r w.val.1)}
  rw [heq]
  exact (isOpen_lt (hF.sub hC).norm hR).inter (isOpen_ne_fun (hF.add continuous_const) continuous_const)

end MovingCuts

end JainFirst.NativeInterface.V2.MarkedAffineSplice
