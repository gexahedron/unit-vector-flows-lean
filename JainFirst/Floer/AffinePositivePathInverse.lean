module

public import JainFirst.NativeInterface.V2.AffineTreePath
public import JainFirst.NativeInterface.V2.AffineTreeParent
public import JainFirst.Floer.SewingGaugeInverseFamilies
public import JainFirst.Floer.PolygonFamilyDifferentials
import all JainFirst.NativeInterface.V2.AffineTreePath
import all JainFirst.NativeInterface.V2.AffineTreeContraction
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.Floer.CenteredCayleyEndCharts
import all JainFirst.Floer.SewingGaugeInverseFamilies

/-! Actual inverse path gauges and their joint smoothness on positive affine parent fibres. -/

public noncomputable section

open Complex Function Metric Set TauCeti
open scoped ContDiff

namespace JainFirst.NativeInterface.V2.DomainTree

open Floer Floer.CayleyEnds MarkedAffineSplice

variable {O : Type}

set_option backward.isDefEq.respectTransparency false

/-- Every path dilation is positive when all original sewing parameters are positive. -/
theorem affinePathScale_pos (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (v : Fin (T.edges + 1)) :
    0 < (T.affinePathCoefficients hT p.1 v).1 := by
  cases hv : v using Fin.cases with
  | zero =>
    rw [affinePathCoefficients_zero]
    exact one_pos
  | succ e =>
    rw [affinePathCoefficients_succ]
    exact mul_pos (affinePathScale_pos T hT p hp (T.parent e))
      (edgeDilation_pos T hT p.1 (fun i ↦ (hp i).le) e (hp e))
termination_by v.val
decreasing_by
  have h : (T.parent e).val < e.succ.val := hT.2.1 e
  simpa only [hv] using h

/-- The inverse of the composed affine map, returned to the original
component's output frame. -/
def affinePathInverse (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (v : Fin (T.edges + 1)) (q : SewingParameters T.edges b × ℂ) : ℂ :=
  if T.edges = 0 then q.2 else
    let P := T.affinePathCoefficients hT q.1.1 v
    (outputFrame (T.domain v)).invFun (inverseAffineOnDisc P.1 P.2 q.2)

private theorem affineParent_ne_one (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (hE : T.edges ≠ 0)
    {z : ℂ} (hz : z ∈ (T.affineParentDomain hT p hp).surface) :
    z ≠ 1 := by
  rw [affineParentDomain_surface] at hz
  intro h
  exact hz.2 ⟨0, (affineContract_positive_output T hT p hp (Nat.pos_of_ne_zero hE)).trans h.symm⟩

/-- The explicit inverse agrees with the actual contraction gauge inverse. -/
theorem affinePathInverse_eq_actual (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (v : Fin (T.edges + 1))
    {z : ℂ} (hz : z ∈ (T.affineParentDomain hT p hp).surface) :
    T.affinePathInverse hT v (p, z) =
      ((T.affineContract hT p (fun e ↦ (hp e).le)).gauge v).invFun z := by
  by_cases hzero : T.edges = 0
  · rw [affinePathInverse, ite_eq_left hzero]
    have hg : (T.affineContract hT p (fun e ↦ (hp e).le)).gauge v = DiscAutomorphism.refl := by
      obtain ⟨n, ar, dom, labels, parent, slot⟩ := T
      change n = 0 at hzero
      subst n
      rw [affineContract, affineBounded]
      rfl
    rw [hg]
    rfl
  · rw [affinePathInverse, ite_eq_right hzero]
    dsimp only
    let P := T.affinePathCoefficients hT p.1 v
    let W : ℂ := (inverseCayley z - (P.2 : ℂ)) / (P.1 : ℂ)
    have h1 := affineParent_ne_one T hT p hp hzero hz
    have hP : 0 < P.1 := T.affinePathScale_pos hT p hp v
    have hW : 0 ≤ W.im := by
      unfold W
      rw [div_ofReal_im, sub_im, ofReal_im, sub_zero]
      exact div_nonneg (inverseCayley_im_nonneg hz.1 h1) hP.le
    have hA : ((P.1 : ℝ) : ℂ) * W + (P.2 : ℂ) = inverseCayley z := by
      unfold W
      rw [mul_comm ((P.1 : ℝ) : ℂ), div_mul_cancel₀ _ (ofReal_ne_zero.mpr hP.ne'), sub_add_cancel]
    let g := (T.affineContract hT p (fun e ↦ (hp e).le)).gauge v
    let w := (outputFrame (T.domain v)).invFun (cayley W)
    have hw : w ∈ closedDisc :=
      (outputFrame (T.domain v)).mapsTo_closed_inv (bijOn_sub_I_div_add_I_im_nonneg.mapsTo hW).1
    have h := affinePath_framedGauge T hT p hp v hW
    change (outputFrame _).toFun (g.toFun w) = cayley (((P.1 : ℝ) : ℂ) * W + (P.2 : ℂ)) at h
    rw [outputFrame_toFun_eq, affineContract_positive_output T hT p hp (Nat.pos_of_ne_zero hzero),
      inv_one, one_mul, hA, cayley_inverseCayley h1] at h
    change w = g.invFun z
    rw [← h, g.inverse.1 hw]

set_option maxHeartbeats 600000 in
/-- The genuine inverse parametrization is ambient-smooth at every point
of the positive punctured parent, including the boundary sides. -/
theorem affinePathInverse_contDiffAt (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (v : Fin (T.edges + 1))
    {z : ℂ} (hz : z ∈ (T.affineParentDomain hT p hp).surface) :
    ContDiffAt ℝ ∞ (T.affinePathInverse hT v) (p, z) := by
  by_cases hzero : T.edges = 0
  · have he : T.affinePathInverse hT v = (Prod.snd : SewingParameters T.edges b × ℂ → ℂ) := by
      funext q
      rw [affinePathInverse, ite_eq_left hzero]
    rw [he]
    exact contDiffAt_snd
  · let P : SewingParameters T.edges b → ℝ × ℝ := fun q ↦ T.affinePathCoefficients hT q.1 v
    have he : T.affinePathInverse hT v = fun q : SewingParameters T.edges b × ℂ ↦
        (T.domain v).puncture 0 * inverseAffineOnDisc (P q.1).1 (P q.1).2 q.2 := by
      funext q
      rw [affinePathInverse, ite_eq_right hzero, outputFrame_invFun_eq]
    rw [he]
    have hP : ContDiffAt ℝ ∞ P p :=
      (affinePathCoefficients_contDiffAt T hT p.1 (fun e ↦ (hp e).le) v).comp p contDiffAt_fst
    have hPos : 0 < (P p).1 := T.affinePathScale_pos hT p hp v
    have hV := affineInverse_contDiffAt (p := (p,z))
      (m := fun q ↦ (P q).1) (b := fun q ↦ (P q).2)
      hP.fst hP.snd hPos hz.1 (affineParent_ne_one T hT p hp hzero hz)
    exact (contDiffAt_const (c := (T.domain v).puncture 0)).mul hV

/-- The source derivative of the actual inverse is the ordinary partial
derivative of the jointly smooth inverse formula on the positive parent. -/
theorem affinePathInverse_fderivWithin_actual (T : DomainTree O) (hT : T.Valid) {b : ℕ}
    (p : SewingParameters T.edges b) (hp : SewingPositive p) (v : Fin (T.edges + 1))
    {z : ℂ} (hz : z ∈ (T.affineParentDomain hT p hp).surface) :
    fderivWithin ℝ ((T.affineContract hT p (fun e ↦ (hp e).le)).gauge v).invFun closedDisc z =
      fderiv ℝ (fun w ↦ T.affinePathInverse hT v (p, w)) z := by
  let g := (T.affineContract hT p (fun e ↦ (hp e).le)).gauge v
  have he : EqOn g.symm.toFun (fun w ↦ T.affinePathInverse hT v (p, w))
      (T.affineParentDomain hT p hp).surface := fun _ hw ↦ (T.affinePathInverse_eq_actual hT p hp v hw).symm
  have h : ContDiffAt ℝ ∞ (fun w ↦ T.affinePathInverse hT v (p, w)) z :=
    (T.affinePathInverse_contDiffAt hT p hp v hz).comp z ((contDiffAt_const (c := p)).prodMk contDiffAt_id)
  exact discAutomorphism_fderivWithin_eq_formula g.symm he hz (h.differentiableAt (by simp))

end JainFirst.NativeInterface.V2.DomainTree
