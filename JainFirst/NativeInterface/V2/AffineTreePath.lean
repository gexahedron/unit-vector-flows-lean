module

public import JainFirst.NativeInterface.V2.AffineTreeDilation
public import JainFirst.NativeInterface.V2.AffineRootGauge
import all JainFirst.NativeInterface.V2.AffineTreeDilation
import all JainFirst.NativeInterface.V2.AffineTreeWidths
import all JainFirst.NativeInterface.V2.AffineRootGauge
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineSewingCoordinates
import all JainFirst.NativeInterface.V2.DegeneratingBoundaryAffine
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.Coherence
import all JainFirst.NativeInterface.Coherence
import all JainFirst.Floer.Polygon
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
The affine gauges on a positive fibre compose along the original root
paths. Their coefficients extend through zero scales as ordinary smooth
functions in a neighborhood of every nonnegative parameter.
-/

open Complex Function Set TauCeti
open scoped BigOperators ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer MarkedAffineSplice

set_option backward.isDefEq.respectTransparency false

variable {O : Type}

/-- Real offset carrying the child's first finite mark to the node. -/
def edgeOffset (T : DomainTree O) (hT : T.Valid) (p : Fin T.edges → ℝ) (e : Fin T.edges) : ℝ :=
  finiteCoordinate (T.domain (T.parent e)) (T.slot e) -
    T.edgeDilation hT p e * T.firstFiniteCoordinate hT e.succ

/-- Dilation and offset of a component in the original root output frame.
Zero factors are allowed, so a severed path maps to its attachment point. -/
def affinePathCoefficients (T : DomainTree O) (hT : T.Valid) (p : Fin T.edges → ℝ)
    (v : Fin (T.edges + 1)) : ℝ × ℝ :=
  if hv : v = 0 then (1, 0) else
    let e := v.pred hv
    let P := T.affinePathCoefficients hT p (T.parent e)
    (P.1 * T.edgeDilation hT p e, P.1 * T.edgeOffset hT p e + P.2)
termination_by v.val
decreasing_by
  have h := hT.2.1 (v.pred hv)
  rw [Fin.succ_pred v hv] at h
  exact h

theorem affinePathCoefficients_zero (T : DomainTree O) (hT : T.Valid) (p : Fin T.edges → ℝ) :
    T.affinePathCoefficients hT p 0 = (1, 0) := by
  rw [affinePathCoefficients, dite_eq_left rfl]

theorem affinePathCoefficients_succ (T : DomainTree O) (hT : T.Valid) (p : Fin T.edges → ℝ)
    (e : Fin T.edges) :
    T.affinePathCoefficients hT p e.succ =
      let P := T.affinePathCoefficients hT p (T.parent e)
      (P.1 * T.edgeDilation hT p e, P.1 * T.edgeOffset hT p e + P.2) := by
  rw [affinePathCoefficients, dite_eq_right e.succ_ne_zero, Fin.pred_succ]

theorem edgeDilation_nonneg (T : DomainTree O) (hT : T.Valid) (p : Fin T.edges → ℝ)
    (hp : ∀ e, 0 ≤ p e) (e : Fin T.edges) : 0 ≤ T.edgeDilation hT p e := by
  rcases (hp e).eq_or_lt with h | h
  · rw [edgeDilation_zero T hT p e h.symm]
  · exact (edgeDilation_pos T hT p hp e h).le

theorem affinePathScale_nonneg (T : DomainTree O) (hT : T.Valid) (p : Fin T.edges → ℝ)
    (hp : ∀ e, 0 ≤ p e) (v : Fin (T.edges + 1)) : 0 ≤ (T.affinePathCoefficients hT p v).1 := by
  cases hv : v using Fin.cases with
  | zero => rw [affinePathCoefficients_zero]; exact zero_le_one
  | succ e =>
    rw [affinePathCoefficients_succ]
    exact mul_nonneg (affinePathScale_nonneg T hT p hp (T.parent e)) (edgeDilation_nonneg T hT p hp e)
termination_by v.val
decreasing_by
  have h : (T.parent e).val < e.succ.val := hT.2.1 e
  simpa only [hv] using h

theorem assembledWidth_contDiffAt (T : DomainTree O) (hT : T.Valid) (p : Fin T.edges → ℝ)
    (hp : ∀ e, 0 ≤ p e) (v : Fin (T.edges + 1)) :
    ContDiffAt ℝ ∞ (fun q ↦ T.assembledWidth hT q v) p := by
  let C := inputWidth (T.domain v) (arity_pos hT v)
  let B (q : Fin T.edges → ℝ) (e : Fin T.edges) : ℝ :=
    if T.parent e = v ∧ T.lastInput e then
      let w := T.assembledWidth hT q e.succ
      (2 * oneNodeScale (q e)) * w / (1 + w)
    else 0
  have hWidth (q : Fin T.edges → ℝ) : T.assembledWidth hT q v = C + ∑ e, B q e := by
    rw [assembledWidth]
    simp only [C, B, dite_eq_ite]
  simp only [hWidth]
  refine contDiffAt_const.add (ContDiffAt.sum fun e _ ↦ ?_)
  by_cases h : T.parent e = v ∧ T.lastInput e
  · simp only [B, ite_eq_left h]
    have hw := assembledWidth_contDiffAt T hT p hp e.succ
    have hr : ContDiffAt ℝ ∞ (fun q : Fin T.edges → ℝ ↦ 2 * oneNodeScale (q e)) p :=
      (contDiff_const.mul (contDiff_oneNodeScale.comp (contDiff_apply ℝ (fun _ : Fin T.edges ↦ ℝ) e))).contDiffAt
    have hd : 1 + T.assembledWidth hT p e.succ ≠ 0 :=
      (add_pos_of_pos_of_nonneg one_pos (assembledWidth_nonneg T hT p hp e.succ)).ne'
    exact (hr.mul hw).fun_div (contDiffAt_const.add hw) hd
  · simp only [B, ite_eq_right h]
    exact contDiffAt_const
termination_by T.edges - v.val
decreasing_by
  have h : T.parent e = v ∧ T.lastInput e := by assumption
  have hr := hT.2.1 e
  rw [h.1] at hr
  change v.val < e.succ.val at hr
  have _he := e.isLt
  simp only [Fin.val_succ] at hr ⊢
  omega

theorem edgeDilation_contDiffAt (T : DomainTree O) (hT : T.Valid) (p : Fin T.edges → ℝ)
    (hp : ∀ e, 0 ≤ p e) (e : Fin T.edges) : ContDiffAt ℝ ∞ (fun q ↦ T.edgeDilation hT q e) p := by
  let g := inputGap (T.domain (T.parent e)) (T.slot e)
  have hw := assembledWidth_contDiffAt T hT p hp e.succ
  have hr : ContDiffAt ℝ ∞ (fun q : Fin T.edges → ℝ ↦ (2 * oneNodeScale (q e)) * g) p :=
    ((contDiff_const.mul (contDiff_oneNodeScale.comp (contDiff_apply ℝ (fun _ : Fin T.edges ↦ ℝ) e))).mul
      contDiff_const).contDiffAt
  have hd : g + T.assembledWidth hT p e.succ ≠ 0 :=
    (add_pos_of_pos_of_nonneg (inputGap_pos _ _) (assembledWidth_nonneg T hT p hp e.succ)).ne'
  exact hr.fun_div (contDiffAt_const.add hw) hd

theorem affinePathCoefficients_contDiffAt (T : DomainTree O) (hT : T.Valid) (p : Fin T.edges → ℝ)
    (hp : ∀ e, 0 ≤ p e) (v : Fin (T.edges + 1)) :
    ContDiffAt ℝ ∞ (fun q ↦ T.affinePathCoefficients hT q v) p := by
  cases hv : v using Fin.cases with
  | zero => simpa only [affinePathCoefficients_zero] using contDiffAt_const (c := ((1, 0) : ℝ × ℝ))
  | succ e =>
    simp only [affinePathCoefficients_succ]
    have h := affinePathCoefficients_contDiffAt T hT p hp (T.parent e)
    have hs := edgeDilation_contDiffAt T hT p hp e
    have ho : ContDiffAt ℝ ∞ (fun q ↦ T.edgeOffset hT q e) p := by
      unfold edgeOffset
      exact contDiffAt_const.sub (hs.mul contDiffAt_const)
    exact (h.fst.mul hs).prodMk ((h.fst.mul ho).add h.snd)
termination_by v.val
decreasing_by
  have h : (T.parent e).val < e.succ.val := hT.2.1 e
  simpa only [hv] using h

private theorem upperAffine_im_nonneg {s b : ℝ} {w : ℂ} (hs : 0 ≤ s) (hw : 0 ≤ w.im) :
    0 ≤ (((s : ℂ) * w) + (b : ℂ)).im := by
  simpa only [add_im, mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] using mul_nonneg hs hw

/-- At positive parameters the root-framed actual rescaling is the
Cayley transform of the composite affine map along the original path. -/
private theorem affinePath_framedGauge (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (v : Fin (T.edges + 1))
    {w : ℂ} (hw : 0 ≤ w.im) :
    (outputFrame ((T.affineContract hT p (fun e ↦ (hp e).le)).contraction.tree.domain 0)).toFun
      (((T.affineContract hT p (fun e ↦ (hp e).le)).gauge v).toFun ((outputFrame (T.domain v)).invFun (cayley w))) =
      cayley (((T.affinePathCoefficients hT p.1 v).1 : ℂ) * w + ((T.affinePathCoefficients hT p.1 v).2 : ℂ)) := by
  let hnn : ∀ e, 0 ≤ p.1 e := fun e ↦ (hp e).le
  let A := T.affineContract hT p hnn
  have hwD : cayley w ∈ closedDisc := (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hw).1
  cases hv : v using Fin.cases with
  | zero =>
    rw [affinePathCoefficients_zero, affineContract_root_frame T hT p hnn,
      (outputFrame (T.domain 0)).inverse.2 hwD]
    simp only [ofReal_one, ofReal_zero, one_mul, add_zero]
  | succ e =>
    let C := outputFrame (T.domain e.succ)
    let R := outputFrame (T.domain (T.parent e))
    let z := C.invFun (cayley w)
    let s := T.edgeDilation hT p.1 e
    let o := T.edgeOffset hT p.1 e
    let F := BoundaryAffine.between s (T.firstFiniteCoordinate hT e.succ)
      (finiteCoordinate (T.domain (T.parent e)) (T.slot e)) (edgeDilation_pos T hT p.1 hnn e (hp e))
    let W : ℂ := (s : ℂ) * w + (o : ℂ)
    have hW : 0 ≤ W.im := upperAffine_im_nonneg F.scale_pos.le hw
    have hz : z ∈ closedDisc := C.mapsTo_closed_inv hwD
    have h := affineContract_relative_dilation T hT p hnn e (hp e) hz
    change (A.gauge (T.parent e)).invFun ((A.gauge e.succ).toFun z) = R.invFun (F.gauge.toFun (C.toFun z)) at h
    change _ = R.invFun (F.gauge.toFun (C.toFun (C.invFun (cayley w)))) at h
    rw [C.inverse.2 hwD, F.gauge_cayley hw] at h
    change _ = R.invFun (cayley W) at h
    have hg := congrArg (A.gauge (T.parent e)).toFun h
    rw [(A.gauge (T.parent e)).inverse.2 ((A.gauge e.succ).mapsTo_closed hz)] at hg
    change (outputFrame (A.contraction.tree.domain 0)).toFun ((A.gauge e.succ).toFun z) = _
    rw [hg, affinePath_framedGauge T hT p hp (T.parent e) hW, affinePathCoefficients_succ]
    dsimp only [W, s, o]
    push_cast
    congr 1
    ring
termination_by v.val
decreasing_by
  have h : (T.parent e).val < e.succ.val := hT.2.1 e
  simpa only [hv] using h

/-- Every finite real coordinate is carried by the composite affine map
under the actual positive gauge, in the two output frames. -/
theorem affinePath_framedGauge_real (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (v : Fin (T.edges + 1)) (x : ℝ) :
    let A := T.affineContract hT p (fun e ↦ (hp e).le)
    let P := T.affinePathCoefficients hT p.1 v
    (outputFrame (A.contraction.tree.domain 0)).toFun
      ((A.gauge v).toFun ((outputFrame (T.domain v)).invFun (realBoundaryPoint x))) =
      realBoundaryPoint (P.1 * x + P.2) := by
  have h := affinePath_framedGauge T hT p hp v (w := (x : ℂ)) (by simp)
  simpa only [cayley, realBoundaryPoint, ofReal_add, ofReal_mul] using h

/-- The fully sewn parent map extended over zero coordinates on the original
punctured components. At a zero edge it collapses the child to its seam. -/
def affinePathEmbed (T : DomainTree O) (hT : T.Valid) {b : ℕ} (v : Fin (T.edges + 1))
    (p : SewingParameters T.edges b) (z : ℂ) : ℂ :=
  if T.edges = 0 then z else
    let P := T.affinePathCoefficients hT p.1 v
    cayley ((P.1 : ℂ) * inverseCayley ((outputFrame (T.domain v)).toFun z) + (P.2 : ℂ))

theorem affinePathEmbed_eq_actual (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (v : Fin (T.edges + 1)) :
    EqOn (T.affinePathEmbed hT v p) ((T.affineContract hT p (fun e ↦ (hp e).le)).gauge v).toFun
      (T.domain v).surface := by
  intro z hz
  by_cases hzero : T.edges = 0
  · rw [affinePathEmbed, ite_eq_left hzero]
    have hg : (T.affineContract hT p (fun e ↦ (hp e).le)).gauge v = DiscAutomorphism.refl := by
      obtain ⟨n, ar, dom, labels, parent, slot⟩ := T
      change n = 0 at hzero
      subst n
      rw [affineContract, affineBounded]
      rfl
    rw [hg]
    rfl
  · rw [affinePathEmbed, ite_eq_right hzero]
    have hF := outputFrame_on_surface hz
    have h := affinePath_framedGauge T hT p hp v (inverseCayley_im_nonneg hF.1 hF.2)
    rw [cayley_inverseCayley hF.2, (outputFrame (T.domain v)).inverse.1 hz.1,
      outputFrame_toFun_eq, affineContract_positive_output T hT p hp (Nat.pos_of_ne_zero hzero),
      inv_one, one_mul] at h
    exact h.symm

/-- The rational path extension is jointly smooth at every nonnegative
parameter and every point of the actual original punctured component. -/
theorem affinePathEmbed_contDiffAt (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (v : Fin (T.edges + 1)) (p : SewingParameters T.edges b) (hp : ∀ e, 0 ≤ p.1 e)
    {z : ℂ} (hz : z ∈ (T.domain v).surface) :
    ContDiffAt ℝ ∞ (fun q : SewingParameters T.edges b × ℂ ↦ T.affinePathEmbed hT v q.1 q.2) (p, z) := by
  by_cases hzero : T.edges = 0
  · simp only [affinePathEmbed, ite_eq_left hzero]
    exact contDiff_snd.contDiffAt
  · simp only [affinePathEmbed, ite_eq_right hzero]
    let X := SewingParameters T.edges b × ℂ
    let P (q : X) := T.affinePathCoefficients hT q.1.1 v
    let U (q : X) := (outputFrame (T.domain v)).toFun q.2
    let W (q : X) := ((P q).1 : ℂ) * inverseCayley (U q) + ((P q).2 : ℂ)
    have hP : ContDiffAt ℝ ∞ P (p, z) :=
      (affinePathCoefficients_contDiffAt T hT p.1 hp v).comp (p, z) (contDiff_fst.comp contDiff_fst).contDiffAt
    have hU : ContDiffAt ℝ ∞ U (p, z) := by
      dsimp only [U]
      simp only [outputFrame_toFun_eq]
      exact contDiffAt_const.mul contDiff_snd.contDiffAt
    have hF := outputFrame_on_surface hz
    have hInv := (contDiffAt_inverseCayley hF.2).comp (p, z) hU
    have hScale : ContDiffAt ℝ ∞ (fun q : X ↦ ((P q).1 : ℂ)) (p, z) :=
      ofRealCLM.contDiff.contDiffAt.comp (p, z) hP.fst
    have hShift : ContDiffAt ℝ ∞ (fun q : X ↦ ((P q).2 : ℂ)) (p, z) :=
      ofRealCLM.contDiff.contDiffAt.comp (p, z) hP.snd
    have hW : ContDiffAt ℝ ∞ W (p, z) := (hScale.mul hInv).add hShift
    have hWIm : 0 ≤ (W (p, z)).im := upperAffine_im_nonneg (affinePathScale_nonneg T hT p.1 hp v)
      (inverseCayley_im_nonneg hF.1 hF.2)
    have hDen : W (p, z) + I ≠ 0 := by
      intro h
      have he := congrArg Complex.im h
      simp only [add_im, I_im, zero_im] at he
      linarith
    exact (contDiffAt_cayley hDen).comp (p, z) hW

/-- On a zero edge the child image agrees with the image of its actual
parent nodal puncture. -/
theorem affinePathEmbed_zero_edge (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (e : Fin T.edges) (he : p.1 e = 0) (z : ℂ) :
    T.affinePathEmbed hT e.succ p z =
      T.affinePathEmbed hT (T.parent e) p ((T.domain (T.parent e)).puncture (T.slot e).succ) := by
  have hedge : T.edges ≠ 0 := Nat.ne_of_gt (Nat.zero_le _ |>.trans_lt e.isLt)
  simp only [affinePathEmbed, ite_eq_right hedge, affinePathCoefficients_succ, edgeOffset,
    edgeDilation_zero T hT p.1 e he, mul_zero, zero_mul, sub_zero, ofReal_zero, zero_add]
  rw [outputFrame_input]
  change _ = cayley ((↑(T.affinePathCoefficients hT p.1 (T.parent e)).1 : ℂ) *
    inverseCayley (cayley (finiteCoordinate (T.domain (T.parent e)) (T.slot e))) + _)
  rw [inverseCayley_cayley (by simp)]
  push_cast
  rfl

end JainFirst.NativeInterface.V2.DomainTree
