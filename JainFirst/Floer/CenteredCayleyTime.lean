module

public import JainFirst.Floer.CenteredCayleyEndCharts
import all JainFirst.Floer.CenteredCayleyEndCharts
import all JainFirst.Floer.UnaryStripPerturbations
import all JainFirst.Floer.Cards.ClassInvariant3Log
import all JainFirst.Floer.StableStripEdges
import all JainFirst.NativeInterface.V2.OneNodePlumbing

/-! The centered Cayley time and its derivative up to both boundary sides. -/

public noncomputable section

open Complex Filter Function Metric Set TauCeti
open scoped ContDiff Topology

namespace JainFirst.Floer.CayleyEnds

open JainFirst.Floer.StableStrip JainFirst.NativeInterface.V2

theorem halfPlaneCoordinate_contDiffAt {z : ℂ} (hz : z ≠ 1) :
    ContDiffAt ℝ ∞ halfPlaneCoordinate z := by
  unfold halfPlaneCoordinate
  exact UnaryStrip.contDiffAt_complex_div (contDiffAt_const.mul (contDiffAt_const.add contDiffAt_id))
    (contDiffAt_const.sub contDiffAt_id) (sub_ne_zero.mpr hz.symm)

theorem centeredTime_joint_contDiffAt (c : ℝ) {z : ℂ} (hz : z ∈ closedDisc) (h1 : z ≠ 1)
    (hnz : halfPlaneCoordinate z - (c : ℂ) ≠ 0) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ ↦ centeredTime p.1 p.2) (c, z) := by
  let W : ℝ × ℂ → ℂ := fun p ↦ halfPlaneCoordinate p.2 - (p.1 : ℂ)
  have hW : ContDiffAt ℝ ∞ W (c, z) :=
    ((halfPlaneCoordinate_contDiffAt h1).comp (c, z) contDiffAt_snd).sub
      (Complex.ofRealCLM.contDiff.contDiffAt.comp (c, z) contDiffAt_fst)
  have hi : 0 ≤ (W (c, z)).im := by
    change 0 ≤ (inverseCayley z - (c : ℂ)).im
    simpa only [sub_im, ofReal_im, sub_zero] using inverseCayley_im_nonneg hz h1
  have hl := (analyticAt_clog (rotated_mem_slitPlane hi hnz) |>.restrictScalars (𝕜 := ℝ)).contDiffAt.comp
    (c, z) (contDiffAt_const.mul hW : ContDiffAt ℝ ∞ (fun p ↦ -Complex.I * W p) (c, z))
  have ht : ContDiffAt ℝ ∞ (fun p ↦ stripLog (W p)) (c, z) :=
    (UnaryStrip.contDiffAt_complex_div hl.neg contDiffAt_const (ofReal_ne_zero.mpr Real.pi_ne_zero)).add
      contDiffAt_const
  exact Complex.imCLM.contDiff.contDiffAt.comp (c, z) ht

theorem centeredTime_contDiffAt (c : ℝ) {z : ℂ} (hz : z ∈ closedDisc) (h1 : z ≠ 1)
    (hnz : halfPlaneCoordinate z - (c : ℂ) ≠ 0) : ContDiffAt ℝ ∞ (centeredTime c) z := by
  have h : ContDiffAt ℝ ∞ (fun w : ℂ ↦ (c, w)) z :=
    (contDiffAt_const (c := c)).prodMk contDiffAt_id
  exact (centeredTime_joint_contDiffAt c hz h1 hnz).comp z h

/-- The source derivative also varies smoothly with the real center. -/
theorem centeredTime_sourceDiff_contDiffAt (c : ℝ) {z : ℂ} (hz : z ∈ closedDisc) (h1 : z ≠ 1)
    (hnz : halfPlaneCoordinate z - (c : ℂ) ≠ 0) (v : ℂ) :
    ContDiffAt ℝ ∞ (fun p : ℝ × ℂ ↦ fderiv ℝ (centeredTime p.1) p.2 v) (c, z) := by
  let G : (ℝ × ℂ) × ℂ → ℝ × ℂ := fun p ↦ (p.1.1, p.2)
  let F : ℝ × ℂ → ℝ := fun p ↦ centeredTime p.1 p.2
  have hG : ContDiff ℝ ∞ G := (contDiff_fst.comp contDiff_fst).prodMk contDiff_snd
  have hF : ContDiffAt ℝ ∞ F (c, z) := centeredTime_joint_contDiffAt c hz h1 hnz
  let f : (ℝ × ℂ) → ℂ → ℝ := fun p ↦ centeredTime p.1
  have hpart : ContDiffAt ℝ ∞ f.uncurry ((c, z), z) :=
    ContDiffAt.comp ((c, z), z) (g := F) (f := G) hF hG.contDiffAt
  exact (ContDiffAt.fderiv (f := f) (g := Prod.snd) hpart contDiffAt_snd (by simp)).clm_apply contDiffAt_const

private theorem realStripLog_time {w : ℂ} (hw : w.im = 0) (hnz : w ≠ 0) :
    (stripLog w).im = 0 ∨ (stripLog w).im = 1 := by
  have hr : (w.re : ℂ) = w := by apply Complex.ext <;> simp [hw]
  rcases lt_or_gt_of_ne (show w.re ≠ 0 by intro h; exact hnz (by rw [← hr, h, ofReal_zero])) with hn | hp
  · let s := -Real.log (-w.re) / Real.pi
    have he : -Real.pi * s = Real.log (-w.re) := by
      dsimp [s]
      field_simp [Real.pi_ne_zero]
    have h := stripLog_stripExp (s := s) (t := 0) (by norm_num [closedStrip])
    rw [stripExp_edge_zero, he, Real.exp_log (neg_pos.mpr hn), ofReal_neg, neg_neg, hr] at h
    left
    simpa [stripPoint] using congrArg Complex.im h
  · let s := -Real.log w.re / Real.pi
    have he : -Real.pi * s = Real.log w.re := by
      dsimp [s]
      field_simp [Real.pi_ne_zero]
    have h := stripLog_stripExp (s := s) (t := 1) (by norm_num [closedStrip])
    rw [stripExp_edge_one, he, Real.exp_log hp, hr] at h
    right
    simpa [stripPoint] using congrArg Complex.im h

private theorem centeredTime_boundary (c : ℝ) {z : ℂ} (hb : z ∈ discBoundary) (h1 : z ≠ 1)
    (hnz : halfPlaneCoordinate z - (c : ℂ) ≠ 0) :
    centeredTime c z = 0 ∨ centeredTime c z = 1 := by
  have hi : (halfPlaneCoordinate z).im = 0 := by
    by_contra hn
    have hc : 0 ≤ (halfPlaneCoordinate z).im := inverseCayley_im_nonneg (sphere_subset_closedBall hb) h1
    have hh := (norm_sub_I_div_add_I_lt_one_iff (add_I_ne_zero_of_im_nonneg hc)).2
      (lt_of_le_of_ne hc (Ne.symm hn))
    change ‖cayley (inverseCayley z)‖ < 1 at hh
    rw [cayley_inverseCayley h1, mem_sphere_zero_iff_norm.mp hb] at hh
    exact lt_irrefl 1 hh
  apply realStripLog_time _ hnz
  simp [hi]

theorem centeredTime_tangent (c : ℝ) {z : ℂ} (hb : z ∈ discBoundary) (h1 : z ≠ 1)
    (hnz : halfPlaneCoordinate z - (c : ℂ) ≠ 0) :
    fderiv ℝ (centeredTime c) z (Complex.I * z) = 0 := by
  let γ : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * Complex.I) * z
  have hγ0 : γ 0 = z := by simp [γ]
  have hγ : HasDerivAt γ (Complex.I * z) 0 := by
    have h := ((Complex.ofRealCLM.hasFDerivAt (x := (0 : ℝ))).hasDerivAt.mul_const
      Complex.I).cexp.mul_const z
    simpa [γ] using h
  have hγb (t : ℝ) : γ t ∈ discBoundary := by
    rw [mem_sphere_zero_iff_norm]
    change ‖Complex.exp ((t : ℂ) * Complex.I) * z‖ = 1
    rw [norm_mul, Complex.norm_exp_ofReal_mul_I, mem_sphere_zero_iff_norm.mp hb, mul_one]
  have hne : ∀ᶠ t in 𝓝 (0 : ℝ), γ t ≠ 1 :=
    hγ.continuousAt.eventually_ne (by rw [hγ0]; exact h1)
  have hW : ContinuousAt (fun t ↦ halfPlaneCoordinate (γ t) - (c : ℂ)) 0 := by
    have h := (halfPlaneCoordinate_contDiffAt h1).continuousAt
    rw [← hγ0] at h
    exact (h.comp' hγ.continuousAt).sub continuousAt_const
  have hWne := hW.eventually_ne (show halfPlaneCoordinate (γ 0) - (c : ℂ) ≠ 0 by rw [hγ0]; exact hnz)
  let T := centeredTime c ∘ γ
  let dt := fderiv ℝ (centeredTime c) z (Complex.I * z)
  have hd := ((centeredTime_contDiffAt c (sphere_subset_closedBall hb) h1 hnz).differentiableAt
    (by simp)).hasFDerivAt
  have hT : HasDerivAt T dt 0 := hd.comp_hasDerivAt_of_eq 0 hγ hγ0.symm
  have hh : (fun t ↦ T t * (T t - 1)) =ᶠ[𝓝 (0 : ℝ)] fun _ ↦ 0 := by
    filter_upwards [hne, hWne] with t h1' hw'
    rcases centeredTime_boundary c (hγb t) h1' hw' with h₀ | h₁
    · simp [T, h₀]
    · simp [T, h₁]
  have hzero := (hasDerivAt_const (0 : ℝ) (0 : ℝ)).congr_of_eventuallyEq hh
  have he := (hT.mul (hT.sub_const 1)).unique hzero
  change dt * (centeredTime c (γ 0) - 1) + centeredTime c (γ 0) * dt = 0 at he
  rw [hγ0] at he
  rcases centeredTime_boundary c hb h1 hnz with h₀ | h₁
  · rw [h₀] at he
    linarith
  · rw [h₁] at he
    linarith

/-- The actual differential pulls back to `dt` on the closed half-strip. -/
theorem centeredTime_differential_endChart {n : ℕ} {d : PolygonDomain n} {i : Fin (n + 1)}
    (A : StripLikeEnd d i) {c ρ : ℝ} (hρ : 0 < ρ)
    (hchart : EqOn A.toFun (centeredStrip c ρ) (endHalfStrip (decide (i = 0))))
    {p : ℝ × ℝ} (hp : p ∈ endHalfStrip (decide (i = 0))) (v : ℝ × ℝ) :
    fderiv ℝ (centeredTime c) (A.toFun p)
      (fderivWithin ℝ A.toFun (endHalfStrip (decide (i = 0))) p v) = v.2 := by
  have he := ((A.smooth p hp).differentiableWithinAt (by simp)).hasFDerivWithinAt
  have hz := centeredStrip_closed_ne_one c hρ hp.2
  have hnz : halfPlaneCoordinate (centeredStrip c ρ p) - (c : ℂ) ≠ 0 := by
    rw [halfPlaneCoordinate_centeredStrip c hρ hp.2, add_sub_cancel_left]
    exact mul_ne_zero (ofReal_ne_zero.mpr hρ.ne') (stripExp_ne_zero _ _)
  have htime := ((centeredTime_contDiffAt c hz.1 hz.2 hnz).differentiableAt (by simp)).hasFDerivAt
  rw [← hchart hp] at htime
  have hU := UnaryStrip.uniqueDiffOn_endHalfStrip (decide (i = 0)) p hp
  have ht : EqOn (centeredTime c ∘ A.toFun) Prod.snd (endHalfStrip (decide (i = 0))) := by
    intro q hq
    rw [Function.comp_apply, hchart hq, centeredTime_centeredStrip c hρ hq.2]
  have hc := htime.comp_hasFDerivWithinAt p he
  have hs := (hc.congr' ht.symm hp).fderivWithin hU
  have hd : fderivWithin ℝ (Prod.snd : (ℝ × ℝ) → ℝ) (endHalfStrip (decide (i = 0))) p =
      ContinuousLinearMap.snd ℝ ℝ ℝ :=
    (ContinuousLinearMap.snd ℝ ℝ ℝ).hasFDerivAt.hasFDerivWithinAt.fderivWithin hU
  rw [hd] at hs
  exact (congrArg (fun B : (ℝ × ℝ) →L[ℝ] ℝ ↦ B v) hs).symm

end JainFirst.Floer.CayleyEnds
