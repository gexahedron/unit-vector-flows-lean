module

public import JainFirst.Unconditional.Polygon.Caps.Excision.StripTransport
public import JainFirst.Unconditional.Polygon.Caps.CapInstanceFredholm
public import JainFirst.Unconditional.Polygon.Caps.OutputCapData
import all JainFirst.Unconditional.Polygon.Caps.CapDomain
import all JainFirst.Floer.CenteredCayleyEndCharts
import all JainFirst.Floer.AffineAnchoredEndCharts

/-!
# Shifted cap ends and their cylindrical data (node `linear-excision`, caps ↔ strips)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c (11.9) with the half plane `H` of §11g, in the
weighted norms (8.15)–(8.18): the transplant of a cap onto the full strip of its end reads the part
`{depth ≤ ρ + 1}` of the cap, i.e. the cap's own end AND a window of its core. Both lie in ONE strip-like end of
the cap: the cap end chart shifted by `σ` along the strip (`Rh.strip i (s + σ, t)` for an input cap,
`Rh.strip 0 (−s − σ, 1 − t)` for the output cap). It is the cap end of radius `r e^{−πσ}`
(`stripExp_length_translate`).

* `shiftedInputCapEnd R i σ`, `shiftedOutputCapEnd R σ` (`StripLikeEnd` of the cap domains) with
  `shiftedInputCapEnd_apply`, `shiftedOutputCapEnd_apply`;
* `shiftedInputCapDisplacement`, `shiftedOutputCapDisplacement` (`CapDisplacement`, hence `EndInverse`s);
* `shiftedInputCapData R i L δ σ`, `shiftedOutputCapData R L δ σ`: the cap data with the weight replaced by the
  cylindrical weight `e^{δ|s|}` of the shifted end (`withWeight`; same frame, density, measure), `…_valid`,
  `…_cylindrical` (`CylindricalOnEnds` for `capPerturbation K₀ (shifted end)` when `σ ≤ L + 1`);
* `abs_capWeightExponent_sub_le`: the two weights differ by a bounded factor.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

namespace JainFirst.Unconditional.Polygon.Caps.Excision

open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.Floer.CayleyEnds
  JainFirst.NativeInterface JainFirst.NativeInterface.V2 JainFirst.NativeInterface.V2.MarkedAffineSplice
  JainFirst.Native.StripAnalysis JainFirst.Unconditional.Polygon.Caps
open AffineEndRadiiCaps

/-! ### Profiles -/

theorem capProfile_abs_le_of_nonneg {L s : ℝ} (hL : 0 ≤ L) (hs : 0 ≤ s) : |capProfile L s| ≤ L + 1 := by
  have h1 := Real.smoothTransition.nonneg s
  have h2 := Real.smoothTransition.le_one s
  have h3 := Real.smoothTransition.nonneg (s - L)
  have h4 := Real.smoothTransition.le_one (s - L)
  by_cases hsL : L + 1 ≤ s
  · rw [capProfile_of_ge hL hsL, abs_of_nonneg hL]
    linarith
  · replace hsL := lt_of_not_ge hsL
    unfold capProfile
    rw [abs_le]
    constructor <;> nlinarith [mul_nonneg hs h1, mul_nonneg hs (sub_nonneg.2 h2),
      mul_nonneg (mul_nonneg hs h1) h3, mul_nonneg (mul_nonneg hs h1) (sub_nonneg.2 h4),
      mul_nonneg hs h3, mul_nonneg hs (sub_nonneg.2 h4), mul_nonneg hL h3]

theorem capDepth_shift (c : ℝ) {r : ℝ} (hr : 0 < r) (σ : ℝ) {w : ℂ} (hw : w ≠ c) :
    capDepth c (r * Real.exp (-Real.pi * σ)) w = capDepth c r w - σ := by
  have hpos : 0 < normSq (w - c) := normSq_pos.mpr (sub_ne_zero.mpr hw)
  have key : normSq (w - c) / (r * Real.exp (-Real.pi * σ)) ^ 2 =
      normSq (w - c) / r ^ 2 * Real.exp (2 * Real.pi * σ) := by
    rw [mul_pow, ← Real.exp_nat_mul, show ((2 : ℕ) : ℝ) * (-Real.pi * σ) = -(2 * Real.pi * σ) by
      push_cast; ring, Real.exp_neg]
    field_simp
  unfold capDepth
  rw [key, Real.log_mul (by positivity) (Real.exp_pos _).ne', Real.log_exp]
  field_simp
  ring

/-- **The two cap weights differ by a bounded factor**: the exponent of the shifted cylindrical weight and the
cap exponent differ by at most `σ + 2L + 2`. -/
theorem abs_capWeightExponent_sub_le (c : ℝ) {r : ℝ} (hr : 0 < r) {L σ : ℝ} (hL : 0 ≤ L) (hσ : 0 ≤ σ)
    (w : ℂ) :
    |capWeightExponent c (r * Real.exp (-Real.pi * σ)) 0 w - capWeightExponent c r L w| ≤
      σ + 2 * L + 2 := by
  by_cases hw : w = c
  · simp only [capWeightExponent, hw, ite_true, zero_sub, abs_neg, abs_of_nonneg hL]
    linarith
  · simp only [capWeightExponent, hw, ite_false]
    rw [capDepth_shift c hr σ hw]
    set s := capDepth c r w
    by_cases hs : s ≤ 0
    · rw [capProfile_of_nonpos le_rfl (by linarith), capProfile_of_nonpos hL hs,
        abs_of_nonpos (by linarith : s - σ ≤ 0), abs_of_nonpos hs]
      rw [show -(s - σ) - -s = σ by ring, abs_of_nonneg hσ]
      linarith
    · replace hs := lt_of_not_ge hs
      have hP := capProfile_abs_le_of_nonneg hL hs.le
      by_cases hs' : s - σ ≤ 0
      · rw [capProfile_of_nonpos le_rfl hs', abs_of_nonpos hs']
        calc |-(s - σ) - capProfile L s| ≤ |-(s - σ)| + |capProfile L s| := abs_sub _ _
          _ ≤ σ + (L + 1) := by
            rw [abs_of_nonneg (by linarith : 0 ≤ -(s - σ))]
            exact add_le_add (by linarith) hP
          _ ≤ σ + 2 * L + 2 := by linarith
      · replace hs' := lt_of_not_ge hs'
        have hP0 := capProfile_abs_le_of_nonneg le_rfl hs'.le
        calc |capProfile 0 (s - σ) - capProfile L s| ≤ |capProfile 0 (s - σ)| + |capProfile L s| :=
              abs_sub _ _
          _ ≤ (0 + 1) + (L + 1) := add_le_add hP0 hP
          _ ≤ σ + 2 * L + 2 := by linarith

theorem centeredStrip_shift (c r σ : ℝ) (p : ℝ × ℝ) :
    centeredStrip c (r * Real.exp (-Real.pi * σ)) p = centeredStrip c r (p.1 + σ, p.2) := by
  unfold centeredStrip
  simp only
  rw [stripExp_length_translate]
  push_cast
  ring_nf

theorem capWeightExponent_shift (c : ℝ) {r : ℝ} (hr : 0 < r) (σ L : ℝ) (s t : ℝ) :
    capWeightExponent c (r * Real.exp (-Real.pi * σ)) L ((c : ℂ) + (r : ℂ) * stripExp (s + σ) t) =
      capProfile L s := by
  have hr' : 0 < r * Real.exp (-Real.pi * σ) := by positivity
  have hw : ((c : ℂ) + (r : ℂ) * stripExp (s + σ) t) =
      (c : ℂ) + ((r * Real.exp (-Real.pi * σ) : ℝ) : ℂ) * stripExp s t := by
    rw [stripExp_length_translate]
    push_cast
    ring
  have hne : ((c : ℂ) + ((r * Real.exp (-Real.pi * σ) : ℝ) : ℂ) * stripExp s t) ≠ c := by
    intro h
    have h0 : ((r * Real.exp (-Real.pi * σ) : ℝ) : ℂ) * stripExp s t = 0 := by linear_combination h
    exact mul_ne_zero (ofReal_ne_zero.mpr hr'.ne') (stripExp_ne_zero' s t) h0
  rw [hw]
  simp only [capWeightExponent, hne, ↓reduceIte]
  rw [capDepth_strip c hr' s t]

section Ends

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

/-! ### Shifted input cap end -/

theorem shiftedRadius_pos (i : Fin (n + 1)) (σ : ℝ) : 0 < R.radius i * Real.exp (-Real.pi * σ) :=
  mul_pos (R.radius_pos i) (Real.exp_pos _)

private theorem strip_shift_eq (i : Fin (n + 1)) (σ : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    (outputFrame d).invFun ((scaleGauge (R.center i) (R.radius i * Real.exp (-Real.pi * σ))
      (shiftedRadius_pos R i σ) 0).gauge.toFun ((canonicalEndChart 0).toFun p)) =
      R.strip i (p.1 + σ, p.2) := by
  rw [scaleGauge_strip _ _ _ 0 hp, centeredStrip_shift]
  rfl

/-- **The shifted input cap end** `p ↦ Rh.strip i (p.1 + σ, p.2)` on `{s ≤ 0}`. -/
def shiftedInputCapEnd (i : Fin (n + 1)) (σ : ℝ) : StripLikeEnd (inputCapDomain d) 0 :=
  (canonicalEndChart 0).transportMarked
    ((scaleGauge (R.center i) (R.radius i * Real.exp (-Real.pi * σ)) (shiftedRadius_pos R i σ)
      0).gauge.trans (outputFrame d).symm)
    (by
      change (outputFrame d).invFun ((scaleGauge (R.center i) (R.radius i * Real.exp (-Real.pi * σ))
        (shiftedRadius_pos R i σ) 0).gauge.toFun (canonicalDomain.puncture 0)) = d.puncture 0
      rw [puncture_zero, BoundaryAffine.gauge_one, ← outputFrame_output d]
      exact (outputFrame d).inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary 0)))
    (by simp)
    (by
      intro p hp
      change (outputFrame d).invFun ((scaleGauge (R.center i) (R.radius i * Real.exp (-Real.pi * σ))
        (shiftedRadius_pos R i σ) 0).gauge.toFun ((canonicalEndChart 0).toFun p)) ∈
          (inputCapDomain d).surface
      rw [strip_shift_eq R i σ hp.2]
      have hq : ((p.1 + σ, p.2) : ℝ × ℝ) ∈ closedStrip := hp.2
      rw [inputCapDomain, mem_capDomain_surface]
      exact ⟨strip_mem_closedDisc R i hq, strip_ne_puncture_zero R i hq⟩)

theorem shiftedInputCapEnd_apply (i : Fin (n + 1)) (σ : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    (shiftedInputCapEnd R i σ).toFun p = R.strip i (p.1 + σ, p.2) := by
  unfold shiftedInputCapEnd
  rw [StripLikeEnd.transportMarked_apply]
  exact strip_shift_eq R i σ hp

/-- The displacement `(W − c_i) / (r_i e^{−πσ})` of the shifted input cap end. -/
@[expose] def shiftedInputCapDisplacement (i : Fin (n + 1)) (σ : ℝ) :
    CapDisplacement (shiftedInputCapEnd R i σ) where
  toFun z := (outputHalfPlaneCoordinate (inputCapDomain d) z - (R.center i : ℂ)) /
    ((R.radius i * Real.exp (-Real.pi * σ) : ℝ) : ℂ)
  smooth z hz := ((outputHalfPlaneCoordinate_contDiffAt _ hz).sub contDiffAt_const).div_const _
  im_nonneg z hz := by
    rw [Complex.div_ofReal_im, Complex.sub_im, Complex.ofReal_im, sub_zero]
    exact div_nonneg (outputHalfPlaneCoordinate_im_nonneg _ hz) (shiftedRadius_pos R i σ).le
  injOn z₁ h₁ z₂ h₂ h := by
    have hr : ((R.radius i * Real.exp (-Real.pi * σ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (shiftedRadius_pos R i σ).ne'
    have hW : outputHalfPlaneCoordinate (inputCapDomain d) z₁ =
        outputHalfPlaneCoordinate (inputCapDomain d) z₂ := by
      have := (div_left_inj₀ hr).1 h
      simpa using this
    rw [← fromOutputHalfPlane_left _ h₁, hW, fromOutputHalfPlane_left _ h₂]
  on_end q hq := by
    have hr : ((R.radius i * Real.exp (-Real.pi * σ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (shiftedRadius_pos R i σ).ne'
    have hq' : ((q.1 + σ, q.2) : ℝ × ℝ) ∈ closedStrip := hq.2
    have hr0 : (R.radius i : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (R.radius_pos i).ne'
    have he0 : ((Real.exp (-Real.pi * σ) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (Real.exp_pos _).ne'
    rw [shiftedInputCapEnd_apply R i σ hq.2, inputCapCoord_strip R i hq', stripExp_length_translate,
      add_sub_cancel_left, Complex.ofReal_mul]
    field_simp

/-! ### Shifted output cap end -/

theorem shiftedOutputRadius_pos (σ : ℝ) : 0 < R.radius 0 * Real.exp (-Real.pi * -σ) :=
  mul_pos (R.radius_pos 0) (Real.exp_pos _)

private theorem strip_shift_eq_output (σ : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    (outputFrame d).invFun ((scaleGauge (R.center 0) (R.radius 0 * Real.exp (-Real.pi * -σ))
      (shiftedOutputRadius_pos R σ) 1).gauge.toFun ((canonicalEndChart 1).toFun p)) =
      R.strip 0 (p.1 - σ, p.2) := by
  rw [scaleGauge_strip _ _ _ 1 hp, centeredStrip_shift, ← sub_eq_add_neg]
  rfl

/-- The output chart shifted by `−σ` on the input half strip `{s ≥ 0}`: an input end at `ζ₁` of the
two-punctured domain. -/
def shiftedOutputExtension (σ : ℝ) : StripLikeEnd (outputPairDomain d hn) 1 :=
  (canonicalEndChart 1).transportMarked
    ((scaleGauge (R.center 0) (R.radius 0 * Real.exp (-Real.pi * -σ)) (shiftedOutputRadius_pos R σ)
      1).gauge.trans (outputFrame d).symm)
    (by
      change (outputFrame d).invFun ((scaleGauge (R.center 0) (R.radius 0 * Real.exp (-Real.pi * -σ))
        (shiftedOutputRadius_pos R σ) 1).gauge.toFun (canonicalDomain.puncture 1)) =
          (outputPairDomain d hn).puncture 1
      rw [scaleGauge_input, outputPairDomain_puncture_one]
      change (outputFrame d).invFun (realBoundaryPoint (finiteCoordinate d ⟨0, hn⟩)) =
        d.puncture (⟨0, hn⟩ : Fin n).succ
      rw [← outputFrame_input]
      exact (outputFrame d).inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary _)))
    (by simp)
    (by
      intro p hp
      change (outputFrame d).invFun ((scaleGauge (R.center 0) (R.radius 0 * Real.exp (-Real.pi * -σ))
        (shiftedOutputRadius_pos R σ) 1).gauge.toFun ((canonicalEndChart 1).toFun p)) ∈
          (outputPairDomain d hn).surface
      rw [strip_shift_eq_output R σ hp.2]
      have hq : ((p.1 - σ, p.2) : ℝ × ℝ) ∈ closedStrip := hp.2
      refine ⟨strip_mem_closedDisc R 0 hq, ?_⟩
      rintro ⟨k, hk⟩
      rcases Fin.eq_zero_or_eq_succ k with rfl | ⟨k, rfl⟩
      · rw [outputPairDomain_puncture_zero] at hk
        exact strip_ne_puncture_zero R 0 hq hk.symm
      · have hk1 : (k.succ : Fin 2) = 1 := by fin_cases k; rfl
        rw [hk1, outputPairDomain_puncture_one] at hk
        exact strip_zero_ne_firstInput R hq hk.symm)

theorem shiftedOutputExtension_apply (σ : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    (shiftedOutputExtension R σ).toFun p = R.strip 0 (p.1 - σ, p.2) := by
  unfold shiftedOutputExtension
  rw [StripLikeEnd.transportMarked_apply]
  exact strip_shift_eq_output R σ hp

/-- **The shifted output cap end** `p ↦ Rh.strip 0 (−p.1 − σ, 1 − p.2)` on `{s ≤ 0}`. -/
def shiftedOutputCapEnd (σ : ℝ) : StripLikeEnd (outputCapDomain d hn) 0 :=
  reflectEnd (shiftedOutputExtension R σ) one_ne_zero
    (by rw [outputCapDomain_puncture, outputPairDomain_puncture_one])
    (by
      intro p hp
      have hq := stripReflect_mem_endHalfStrip hp
      change (shiftedOutputExtension R σ).toFun (stripReflect p) ∈ (outputCapDomain d hn).surface
      rw [shiftedOutputExtension_apply R σ hq.2, outputCapDomain, mem_capDomain_surface]
      have hq' : (((stripReflect p).1 - σ, (stripReflect p).2) : ℝ × ℝ) ∈ closedStrip := hq.2
      exact ⟨strip_mem_closedDisc R 0 hq', strip_zero_ne_firstInput R hq'⟩)

theorem shiftedOutputCapEnd_apply (σ : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    (shiftedOutputCapEnd R σ).toFun p = R.strip 0 (-p.1 - σ, 1 - p.2) := by
  unfold shiftedOutputCapEnd
  rw [reflectEnd_apply, shiftedOutputExtension_apply R σ (stripReflect_mem_closedStrip hp)]
  rfl

/-- The displacement `r₀ e^{πσ} · outputCapCoord` of the shifted output cap end. -/
@[expose] def shiftedOutputCapDisplacement (σ : ℝ) : CapDisplacement (shiftedOutputCapEnd R σ) where
  toFun z := ((R.output * Real.exp (Real.pi * σ) : ℝ) : ℂ) * outputCapCoord d hn z
  smooth z hz := contDiffAt_const.mul (outputCapCoord_contDiffAt d hn (ne_firstInput_of_mem hz))
  im_nonneg z hz := by
    rw [Complex.im_ofReal_mul]
    exact mul_nonneg (mul_pos (output_pos R) (Real.exp_pos _)).le
      (outputCapCoord_im_nonneg d hn hz.1)
  injOn z₁ h₁ z₂ h₂ h :=
    outputCapCoord_injOn h₁ h₂
      (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 (mul_pos (output_pos R) (Real.exp_pos _)).ne') h)
  on_end q hq := by
    have hq' : ((q.1 + σ, q.2) : ℝ × ℝ) ∈ closedStrip := hq.2
    have hpt : ((-q.1 - σ, 1 - q.2) : ℝ × ℝ) = (-(q.1 + σ, q.2).1, 1 - (q.1 + σ, q.2).2) := by
      ext
      · simp only [neg_add_rev]
        ring
      · rfl
    rw [shiftedOutputCapEnd_apply R σ hq.2, hpt, outputCapCoord_strip R hq', stripExp_length_translate]
    have h0 : (R.output : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (output_pos R).ne'
    have he : ((Real.exp (Real.pi * σ) : ℝ) : ℂ) * ((Real.exp (-Real.pi * σ) : ℝ) : ℂ) = 1 := by
      rw [← Complex.ofReal_mul, ← Real.exp_add, show Real.pi * σ + -Real.pi * σ = 0 by ring,
        Real.exp_zero, Complex.ofReal_one]
    rw [Complex.ofReal_mul]
    calc (R.output : ℂ) * ((Real.exp (Real.pi * σ) : ℝ) : ℂ) * ((R.output : ℂ)⁻¹ *
          (((Real.exp (-Real.pi * σ) : ℝ) : ℂ) * stripExp q.1 q.2)) =
        ((R.output : ℂ) * (R.output : ℂ)⁻¹) * (((Real.exp (Real.pi * σ) : ℝ) : ℂ) *
          ((Real.exp (-Real.pi * σ) : ℝ) : ℂ)) * stripExp q.1 q.2 := by ring
      _ = stripExp q.1 q.2 := by rw [mul_inv_cancel₀ h0, he, one_mul, one_mul]

end Ends

end JainFirst.Unconditional.Polygon.Caps.Excision
