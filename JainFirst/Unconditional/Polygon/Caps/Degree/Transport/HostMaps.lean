module

public import JainFirst.Unconditional.Polygon.Caps.Degree.Transport.ConformalData
public import JainFirst.Unconditional.Polygon.Caps.OutputCapPlanes
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.NativeInterface.V2.AffineEndDifferential
import TauCeti.Analysis.Complex.UpperHalfPlane.Cayley

/-!
# The half-plane charts of the input and output caps (package A, A4)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11g (the half-plane `H` of Lemma 11.11):
every cap of the host lives in the closed unit disc and is read in a half-plane coordinate.

* `halfPlaneChart e`: for a once-punctured domain `e` (the input cap domain `D̄ \ {ζ₀}`), the output
  half-plane coordinate `W = I (1 + v)/(1 − v)`, `v = ζ₀⁻¹ z`, with inverse `w ↦ ζ₀ (w − I)/(w + I)`;
  `cylindricalFactor_mul_halfPlaneDeriv`: `cylindricalFactor (W) · W' = −π` (the input cap factor).
* `outputCapChart d hn`: the output cap coordinate `V = −(1 − v)/(I (1 + v) − c₀ (1 − v))` of
  `D̄ \ {ζ₁}`, with inverse `u ↦ ζ₀ (1 + u (I − c₀))/(1 − u (I + c₀))`;
  `outputCapFactor_mul_outputCapDeriv`: `outputCapFactor · V' = −π`.

Both are `CapChart`s: bijections of the cap surface onto the closed upper half-plane, the open disc
onto the open half-plane and the boundary onto the real line, holomorphic with holomorphic inverses.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps.Degree

open JainFirst.Floer JainFirst.NativeInterface JainFirst.NativeInterface.V2
  JainFirst.NativeInterface.V2.MarkedAffineSplice JainFirst.Unconditional.Polygon.Caps
open AffineEndRadiiCaps

variable {n : ℕ}

section Common

theorem norm_inv_puncture_mul (e : Domain n) (z : ℂ) : ‖(e.puncture 0)⁻¹ * z‖ = ‖z‖ := by
  rw [norm_mul, norm_inv, norm_puncture_zero, inv_one, one_mul]

theorem normSq_inv_puncture_mul (e : Domain n) (z : ℂ) : normSq ((e.puncture 0)⁻¹ * z) = ‖z‖ ^ 2 := by
  rw [normSq_eq_norm_sq, norm_inv_puncture_mul]

theorem norm_puncture_mul (e : Domain n) (z : ℂ) : ‖e.puncture 0 * z‖ = ‖z‖ := by
  rw [norm_mul, norm_puncture_zero, one_mul]

theorem inv_puncture_mul_ne_one (e : Domain n) {z : ℂ} (hz : z ≠ e.puncture 0) :
    (e.puncture 0)⁻¹ * z ≠ 1 := by
  intro h
  exact hz ((inv_mul_eq_one₀ (puncture_zero_ne_zero e)).1 h).symm

theorem ne_puncture_zero_of_mem_openDisc (e : Domain n) {z : ℂ} (hz : z ∈ openDisc) :
    z ≠ e.puncture 0 := by
  rintro rfl
  have h := mem_ball_zero_iff.1 hz
  rw [norm_puncture_zero] at h
  exact lt_irrefl _ h

theorem mem_surface_zero_iff (e : Domain 0) {z : ℂ} : z ∈ e.surface ↔ ‖z‖ ≤ 1 ∧ z ≠ e.puncture 0 := by
  constructor
  · rintro ⟨hz, h⟩
    exact ⟨mem_closedBall_zero_iff.1 hz, fun he ↦ h ⟨0, he.symm⟩⟩
  · rintro ⟨hz, h⟩
    refine ⟨mem_closedBall_zero_iff.2 hz, ?_⟩
    rintro ⟨i, hi⟩
    have hi0 : i = 0 := Fin.ext (Nat.lt_one_iff.1 i.2)
    rw [hi0] at hi
    exact h hi.symm

theorem cayley_inverseCayley' {v : ℂ} (hv : v ≠ 1) :
    (I * (1 + v) / (1 - v) - I) / (I * (1 + v) / (1 - v) + I) = v := by
  have h1 : 1 - v ≠ 0 := sub_ne_zero.2 (Ne.symm hv)
  have hden : I * (1 + v) / (1 - v) + I = 2 * I / (1 - v) := by
    field_simp
    ring
  have hnum : I * (1 + v) / (1 - v) - I = 2 * I * v / (1 - v) := by
    field_simp
    ring
  have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  rw [hden, hnum]
  field_simp

theorem cylindricalFactor_identity {ζ v : ℂ} (hζ : ζ ≠ 0) (hv : v ≠ 1) :
    ζ * (2 * I / (I * (1 + v) / (1 - v) + I) ^ 2) * -(Real.pi : ℂ) *
      (2 * I * ζ⁻¹ / (1 - v) ^ 2) = -(Real.pi : ℂ) := by
  have h1 : 1 - v ≠ 0 := sub_ne_zero.2 (Ne.symm hv)
  have hden : I * (1 + v) / (1 - v) + I = 2 * I / (1 - v) := by
    field_simp
    ring
  have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  rw [hden]
  field_simp

theorem outputMobius_left {c v : ℂ} (hD : I * (1 + v) - c * (1 - v) ≠ 0) :
    (1 + (-(1 - v) / (I * (1 + v) - c * (1 - v))) * (I - c)) /
      (1 - (-(1 - v) / (I * (1 + v) - c * (1 - v))) * (I + c)) = v := by
  generalize hD' : I * (1 + v) - c * (1 - v) = D at hD ⊢
  have hM : 1 - (-(1 - v) / D) * (I + c) = 2 * I / D := by
    field_simp
    rw [← hD']
    ring
  have hN : 1 + (-(1 - v) / D) * (I - c) = 2 * I * v / D := by
    field_simp
    rw [← hD']
    ring
  have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  rw [hN, hM]
  field_simp

theorem outputMobius_den {c u : ℂ} (hM : 1 - u * (I + c) ≠ 0) :
    I * (1 + (1 + u * (I - c)) / (1 - u * (I + c))) -
      c * (1 - (1 + u * (I - c)) / (1 - u * (I + c))) = 2 * I / (1 - u * (I + c)) := by
  generalize hM' : 1 - u * (I + c) = M at hM ⊢
  field_simp
  rw [← hM']
  ring

theorem outputMobius_right {c u : ℂ} (hM : 1 - u * (I + c) ≠ 0) :
    -(1 - (1 + u * (I - c)) / (1 - u * (I + c))) /
      (I * (1 + (1 + u * (I - c)) / (1 - u * (I + c))) -
        c * (1 - (1 + u * (I - c)) / (1 - u * (I + c)))) = u := by
  rw [outputMobius_den hM]
  generalize hM' : 1 - u * (I + c) = M at hM ⊢
  have h1 : 1 - (1 + u * (I - c)) / M = -(2 * I * u) / M := by
    field_simp
    rw [← hM']
    ring
  have h2I : (2 : ℂ) * I ≠ 0 := mul_ne_zero two_ne_zero I_ne_zero
  rw [h1]
  field_simp

theorem im_I_mul_one_add_div_one_sub (v : ℂ) :
    (I * (1 + v) / (1 - v)).im = (1 - normSq v) / normSq (1 - v) := by
  rw [div_im, ← sub_div]
  congr 1
  simp [normSq_apply]
  ring

end Common

section HalfPlane

/-- The output half-plane coordinate in closed form. -/
theorem outputHalfPlaneCoordinate_eq (e : Domain n) (z : ℂ) :
    outputHalfPlaneCoordinate e z =
      I * (1 + (e.puncture 0)⁻¹ * z) / (1 - (e.puncture 0)⁻¹ * z) := by
  unfold outputHalfPlaneCoordinate
  rw [outputFrame_apply']
  rfl

/-- The inverse of the half-plane coordinate, `w ↦ ζ₀ (w − I)/(w + I)`. -/
@[expose] def halfPlaneInv (e : Domain n) (w : ℂ) : ℂ := e.puncture 0 * ((w - I) / (w + I))

/-- The complex derivative of the half-plane coordinate. -/
@[expose] def halfPlaneDeriv (e : Domain n) (z : ℂ) : ℂ :=
  2 * I * (e.puncture 0)⁻¹ / (1 - (e.puncture 0)⁻¹ * z) ^ 2

/-- The complex derivative of its inverse. -/
@[expose] def halfPlaneInvDeriv (e : Domain n) (w : ℂ) : ℂ := e.puncture 0 * (2 * I / (w + I) ^ 2)

variable (e : Domain n)

theorem hasDerivAt_outputHalfPlaneCoordinate' {z : ℂ} (hz : (e.puncture 0)⁻¹ * z ≠ 1) :
    HasDerivAt (outputHalfPlaneCoordinate e) (halfPlaneDeriv e z) z := by
  have hne : 1 - (e.puncture 0)⁻¹ * z ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  have hf : outputHalfPlaneCoordinate e =
      fun w ↦ I * (1 + (e.puncture 0)⁻¹ * w) / (1 - (e.puncture 0)⁻¹ * w) :=
    funext (outputHalfPlaneCoordinate_eq e)
  rw [hf]
  refine ((((hasDerivAt_id' z).const_mul (e.puncture 0)⁻¹).const_add 1).const_mul I).div
    (((hasDerivAt_id' z).const_mul (e.puncture 0)⁻¹).const_sub 1) hne |>.congr_deriv ?_
  rw [halfPlaneDeriv]
  congr 1
  ring

theorem hasDerivAt_halfPlaneInv {w : ℂ} (hw : w + I ≠ 0) :
    HasDerivAt (halfPlaneInv e) (halfPlaneInvDeriv e w) w := by
  refine (((hasDerivAt_id' w).sub_const I).div ((hasDerivAt_id' w).add_const I) hw).const_mul
    (e.puncture 0) |>.congr_deriv ?_
  simp only [halfPlaneInvDeriv, one_mul, mul_one]
  congr 1
  ring

theorem contDiffAt_halfPlaneInv {w : ℂ} (hw : w + I ≠ 0) : ContDiffAt ℝ ∞ (halfPlaneInv e) w := by
  have h : ContDiffAt ℝ ∞ (fun w : ℂ ↦ e.puncture 0 * ((w - I) * (w + I)⁻¹)) w :=
    contDiffAt_const.mul ((contDiffAt_id.sub contDiffAt_const).mul
      ((contDiffAt_id.add contDiffAt_const).inv hw))
  have he : halfPlaneInv e = fun w : ℂ ↦ e.puncture 0 * ((w - I) * (w + I)⁻¹) := by
    funext w
    rw [halfPlaneInv, div_eq_mul_inv]
  rw [he]
  exact h

theorem measurable_outputHalfPlaneCoordinate : Measurable (outputHalfPlaneCoordinate e) := by
  rw [funext (outputHalfPlaneCoordinate_eq e)]
  fun_prop

theorem measurable_halfPlaneInv : Measurable (halfPlaneInv e) := by
  unfold halfPlaneInv
  fun_prop

theorem halfPlaneInv_outputHalfPlaneCoordinate {z : ℂ} (hz : z ≠ e.puncture 0) :
    halfPlaneInv e (outputHalfPlaneCoordinate e z) = z := by
  rw [halfPlaneInv, outputHalfPlaneCoordinate_eq, cayley_inverseCayley' (inv_puncture_mul_ne_one e hz),
    mul_inv_cancel_left₀ (puncture_zero_ne_zero e)]

theorem outputHalfPlaneCoordinate_halfPlaneInv {w : ℂ} (hw : 0 ≤ w.im) :
    outputHalfPlaneCoordinate e (halfPlaneInv e w) = w := by
  rw [outputHalfPlaneCoordinate_eq, halfPlaneInv, inv_mul_cancel_left₀ (puncture_zero_ne_zero e)]
  exact I_mul_one_add_sub_I_div_add_I_div_one_sub (add_I_ne_zero_of_im_nonneg hw)

theorem norm_halfPlaneInv_le {w : ℂ} (hw : 0 ≤ w.im) : ‖halfPlaneInv e w‖ ≤ 1 := by
  rw [halfPlaneInv, norm_puncture_mul]
  exact (norm_sub_I_div_add_I_le_one_iff (add_I_ne_zero_of_im_nonneg hw)).2 hw

theorem halfPlaneInv_ne_puncture {w : ℂ} (hw : 0 ≤ w.im) : halfPlaneInv e w ≠ e.puncture 0 := by
  intro h
  have h1 : (w - I) / (w + I) = 1 := by
    have := congrArg ((e.puncture 0)⁻¹ * ·) h
    simpa [halfPlaneInv, inv_mul_cancel_left₀ (puncture_zero_ne_zero e),
      inv_mul_cancel₀ (puncture_zero_ne_zero e)] using this
  rw [div_eq_one_iff_eq (add_I_ne_zero_of_im_nonneg hw)] at h1
  have := congrArg Complex.im h1
  simp at this
  linarith

theorem cylindricalFactor_mul_halfPlaneDeriv {z : ℂ} (hz : (e.puncture 0)⁻¹ * z ≠ 1) :
    cylindricalFactor e (outputHalfPlaneCoordinate e z) * halfPlaneDeriv e z = -(Real.pi : ℂ) := by
  rw [cylindricalFactor, halfPlaneDeriv, outputHalfPlaneCoordinate_eq]
  exact cylindricalFactor_identity (puncture_zero_ne_zero e) hz

end HalfPlane

section InputChart

variable (e : Domain 0)

/-- **The half-plane chart of a once-punctured domain** (the input cap domain `D̄ \ {ζ₀}`). -/
@[expose] def halfPlaneChart : CapChart e where
  toFun := outputHalfPlaneCoordinate e
  invFun := halfPlaneInv e
  deriv := halfPlaneDeriv e
  invDeriv := halfPlaneInvDeriv e
  measurable := measurable_outputHalfPlaneCoordinate e
  inv_measurable := measurable_halfPlaneInv e
  im_nonneg _ hz := outputHalfPlaneCoordinate_im_nonneg e hz
  inv_mem _ hw := (mem_surface_zero_iff e).2 ⟨norm_halfPlaneInv_le e hw, halfPlaneInv_ne_puncture e hw⟩
  left_inv _ hz := halfPlaneInv_outputHalfPlaneCoordinate e ((mem_surface_zero_iff e).1 hz).2
  right_inv _ hw := outputHalfPlaneCoordinate_halfPlaneInv e hw
  im_pos z hz := by
    rw [outputHalfPlaneCoordinate_eq, im_I_mul_one_add_div_one_sub, normSq_inv_puncture_mul]
    have hn : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    have hv := inv_puncture_mul_ne_one e (ne_puncture_zero_of_mem_openDisc e hz)
    refine div_pos ?_ (normSq_pos.2 (sub_ne_zero.2 (Ne.symm hv)))
    nlinarith [norm_nonneg z]
  inv_mem_openDisc w hw := by
    rw [mem_ball_zero_iff, halfPlaneInv, norm_puncture_mul]
    exact (norm_sub_I_div_add_I_lt_one_iff (add_I_ne_zero_of_im_nonneg hw.le)).2 hw
  im_eq_zero z hz hb := by
    rw [outputHalfPlaneCoordinate_eq, im_I_mul_one_add_div_one_sub, normSq_inv_puncture_mul,
      mem_sphere_zero_iff_norm.1 hb]
    simp
  inv_mem_boundary w hw := by
    rw [mem_sphere_zero_iff_norm, halfPlaneInv, norm_puncture_mul]
    have hne := add_I_ne_zero_of_im_nonneg hw.ge
    exact le_antisymm ((norm_sub_I_div_add_I_le_one_iff hne).2 hw.ge)
      (not_lt.1 fun h ↦ by rw [norm_sub_I_div_add_I_lt_one_iff hne] at h; linarith)
  contDiffAt _ hz := outputHalfPlaneCoordinate_contDiffAt e hz
  inv_contDiffAt _ hw := contDiffAt_halfPlaneInv e (add_I_ne_zero_of_im_nonneg hw)
  hasDerivAt z hz :=
    hasDerivAt_outputHalfPlaneCoordinate' e (inv_puncture_mul_ne_one e (ne_puncture_zero_of_mem_openDisc e hz))
  inv_hasDerivAt _ hw := hasDerivAt_halfPlaneInv e (add_I_ne_zero_of_im_nonneg hw.le)

theorem halfPlaneChart_toFun : (halfPlaneChart e).toFun = outputHalfPlaneCoordinate e := rfl

theorem halfPlaneChart_factor {z : ℂ} (hz : z ∈ openDisc) :
    cylindricalFactor e (outputHalfPlaneCoordinate e z) * (halfPlaneChart e).deriv z =
      -(Real.pi : ℂ) :=
  cylindricalFactor_mul_halfPlaneDeriv e
    (inv_puncture_mul_ne_one e (ne_puncture_zero_of_mem_openDisc e hz))

end InputChart

section OutputChart

variable (d : Domain n) (hn : 1 ≤ n)

/-- The numerator `1 + u (I − c₀)` of the inverse output cap coordinate. -/
@[expose] def outputCapInvNum (u : ℂ) : ℂ := 1 + u * (I - (affineOutputAnchor d hn : ℂ))

/-- The denominator `1 − u (I + c₀)` of the inverse output cap coordinate. -/
@[expose] def outputCapInvDen (u : ℂ) : ℂ := 1 - u * (I + (affineOutputAnchor d hn : ℂ))

/-- **The inverse of the output cap coordinate**, `u ↦ ζ₀ (1 + u (I − c₀))/(1 − u (I + c₀))`. -/
@[expose] def outputCapInv (u : ℂ) : ℂ := d.puncture 0 * (outputCapInvNum d hn u / outputCapInvDen d hn u)

/-- The complex derivative of the output cap coordinate. -/
@[expose] def outputCapDeriv (z : ℂ) : ℂ := 2 * I * (d.puncture 0)⁻¹ / outputCapDenominator d hn z ^ 2

/-- The complex derivative of its inverse. -/
@[expose] def outputCapInvDeriv (u : ℂ) : ℂ := d.puncture 0 * (2 * I / outputCapInvDen d hn u ^ 2)

theorem outputCapInvDen_ne_zero {u : ℂ} (hu : 0 ≤ u.im) : outputCapInvDen d hn u ≠ 0 := by
  intro h
  have hre := congrArg Complex.re h
  have him := congrArg Complex.im h
  simp [outputCapInvDen] at hre him
  have h1 : u.re = -(u.im * affineOutputAnchor d hn) := by linarith
  rw [h1] at hre
  nlinarith [mul_nonneg hu (sq_nonneg (affineOutputAnchor d hn))]

theorem normSq_outputCapInvNum (u : ℂ) :
    normSq (outputCapInvNum d hn u) = normSq (outputCapInvDen d hn u) - 4 * u.im := by
  simp [outputCapInvNum, outputCapInvDen, normSq_apply]
  ring

theorem norm_outputCapInv_sq {u : ℂ} (hu : 0 ≤ u.im) :
    ‖outputCapInv d hn u‖ ^ 2 = 1 - 4 * u.im / normSq (outputCapInvDen d hn u) := by
  have hM := normSq_pos.2 (outputCapInvDen_ne_zero d hn hu)
  rw [outputCapInv, norm_puncture_mul, norm_div, div_pow, ← normSq_eq_norm_sq,
    ← normSq_eq_norm_sq, normSq_outputCapInvNum]
  field_simp

theorem outputFrame_outputCapInv (u : ℂ) :
    (outputFrame d).toFun (outputCapInv d hn u) = outputCapInvNum d hn u / outputCapInvDen d hn u := by
  rw [outputFrame_apply', outputCapInv, inv_mul_cancel_left₀ (puncture_zero_ne_zero d)]

theorem outputCapDenominator_outputCapInv {u : ℂ} (hu : 0 ≤ u.im) :
    outputCapDenominator d hn (outputCapInv d hn u) = 2 * I / outputCapInvDen d hn u := by
  have hM := outputCapInvDen_ne_zero d hn hu
  rw [outputCapInvDen] at hM
  rw [outputCapDenominator, outputFrame_outputCapInv, outputCapInvNum, outputCapInvDen]
  exact outputMobius_den hM

theorem outputCapDenominator_firstInput :
    outputCapDenominator d hn (d.puncture (AffineEndRadiiCaps.firstInput hn)) = 0 := by
  have h1 : (outputFrame d).toFun (d.puncture (AffineEndRadiiCaps.firstInput hn)) =
      ((affineOutputAnchor d hn : ℂ) - I) / ((affineOutputAnchor d hn : ℂ) + I) := by
    rw [AffineEndRadiiCaps.firstInput, outputFrame_input]
    rfl
  have hcI : (affineOutputAnchor d hn : ℂ) + I ≠ 0 := add_I_ne_zero_of_im_nonneg (by simp)
  rw [outputCapDenominator, h1]
  field_simp
  ring

theorem outputCapInv_ne_firstInput {u : ℂ} (hu : 0 ≤ u.im) :
    outputCapInv d hn u ≠ d.puncture (AffineEndRadiiCaps.firstInput hn) := by
  intro h
  have h1 := outputCapDenominator_outputCapInv d hn hu
  rw [h, outputCapDenominator_firstInput] at h1
  exact div_ne_zero (mul_ne_zero two_ne_zero I_ne_zero) (outputCapInvDen_ne_zero d hn hu) h1.symm

theorem outputCapInv_mem {u : ℂ} (hu : 0 ≤ u.im) :
    outputCapInv d hn u ∈ (outputCapDomain d hn).surface := by
  rw [outputCapDomain, mem_capDomain_surface]
  refine ⟨mem_closedBall_zero_iff.2 ?_, outputCapInv_ne_firstInput d hn hu⟩
  have h := norm_outputCapInv_sq d hn hu
  have hM := normSq_pos.2 (outputCapInvDen_ne_zero d hn hu)
  have : ‖outputCapInv d hn u‖ ^ 2 ≤ 1 := by
    rw [h]
    have : 0 ≤ 4 * u.im / normSq (outputCapInvDen d hn u) := by positivity
    linarith
  nlinarith [norm_nonneg (outputCapInv d hn u)]

theorem outputCapCoord_im_eq (z : ℂ) :
    (outputCapCoord d hn z).im =
      (1 - normSq ((outputFrame d).toFun z)) / normSq (outputCapDenominator d hn z) := by
  unfold outputCapCoord
  rw [div_im, ← sub_div]
  congr 1
  simp [outputCapDenominator, normSq_apply]
  ring

theorem outputCapInv_outputCapCoord {z : ℂ} (hz : z ≠ d.puncture (AffineEndRadiiCaps.firstInput hn)) :
    outputCapInv d hn (outputCapCoord d hn z) = z := by
  have hD := outputCapDenominator_ne_zero d hn hz
  rw [outputCapDenominator, outputFrame_apply'] at hD
  rw [outputCapInv, outputCapInvNum, outputCapInvDen, outputCapCoord, outputCapDenominator,
    outputFrame_apply', outputMobius_left hD, mul_inv_cancel_left₀ (puncture_zero_ne_zero d)]

theorem outputCapCoord_outputCapInv {u : ℂ} (hu : 0 ≤ u.im) :
    outputCapCoord d hn (outputCapInv d hn u) = u := by
  have hM := outputCapInvDen_ne_zero d hn hu
  rw [outputCapInvDen] at hM
  rw [outputCapCoord, outputCapDenominator, outputFrame_outputCapInv, outputCapInvNum, outputCapInvDen]
  exact outputMobius_right hM

theorem hasDerivAt_outputCapCoord {z : ℂ} (hz : z ≠ d.puncture (AffineEndRadiiCaps.firstInput hn)) :
    HasDerivAt (outputCapCoord d hn) (outputCapDeriv d hn z) z := by
  have hD := outputCapDenominator_ne_zero d hn hz
  rw [outputCapDenominator, outputFrame_apply'] at hD
  have hf : outputCapCoord d hn = fun w ↦ -(1 - (d.puncture 0)⁻¹ * w) /
      (I * (1 + (d.puncture 0)⁻¹ * w) - (affineOutputAnchor d hn : ℂ) * (1 - (d.puncture 0)⁻¹ * w)) := by
    funext w
    rw [outputCapCoord, outputCapDenominator, outputFrame_apply']
  rw [hf]
  refine ((((hasDerivAt_id' z).const_mul (d.puncture 0)⁻¹).const_sub 1).neg.div
    (((((hasDerivAt_id' z).const_mul (d.puncture 0)⁻¹).const_add 1).const_mul I).sub
      ((((hasDerivAt_id' z).const_mul (d.puncture 0)⁻¹).const_sub 1).const_mul
        (affineOutputAnchor d hn : ℂ))) hD) |>.congr_deriv ?_
  rw [outputCapDeriv, outputCapDenominator, outputFrame_apply']
  congr 1
  simp only [Pi.neg_apply, Pi.sub_apply]
  ring

theorem hasDerivAt_outputCapInv {u : ℂ} (hu : 0 ≤ u.im) :
    HasDerivAt (outputCapInv d hn) (outputCapInvDeriv d hn u) u := by
  have hM := outputCapInvDen_ne_zero d hn hu
  rw [outputCapInvDen] at hM
  have hf : outputCapInv d hn = fun w ↦ d.puncture 0 * ((1 + w * (I - (affineOutputAnchor d hn : ℂ))) /
      (1 - w * (I + (affineOutputAnchor d hn : ℂ)))) := by
    funext w
    rfl
  rw [hf]
  refine ((((hasDerivAt_id' u).mul_const (I - (affineOutputAnchor d hn : ℂ))).const_add 1).div
    (((hasDerivAt_id' u).mul_const (I + (affineOutputAnchor d hn : ℂ))).const_sub 1) hM).const_mul
      (d.puncture 0) |>.congr_deriv ?_
  rw [outputCapInvDeriv, outputCapInvDen]
  congr 2
  ring

theorem contDiffAt_outputCapInv {u : ℂ} (hu : 0 ≤ u.im) : ContDiffAt ℝ ∞ (outputCapInv d hn) u := by
  have hM := outputCapInvDen_ne_zero d hn hu
  rw [outputCapInvDen] at hM
  have h : ContDiffAt ℝ ∞ (fun w : ℂ ↦ d.puncture 0 * ((1 + w * (I - (affineOutputAnchor d hn : ℂ))) *
      (1 - w * (I + (affineOutputAnchor d hn : ℂ)))⁻¹)) u :=
    contDiffAt_const.mul ((contDiffAt_const.add (contDiffAt_id.mul contDiffAt_const)).mul
      ((contDiffAt_const.sub (contDiffAt_id.mul contDiffAt_const)).inv hM))
  have he : outputCapInv d hn = fun w : ℂ ↦ d.puncture 0 *
      ((1 + w * (I - (affineOutputAnchor d hn : ℂ))) * (1 - w * (I + (affineOutputAnchor d hn : ℂ)))⁻¹) := by
    funext w
    rw [outputCapInv, outputCapInvNum, outputCapInvDen, div_eq_mul_inv]
  rw [he]
  exact h

theorem outputCapFactor_mul_outputCapDeriv {z : ℂ} (hz : z ≠ d.puncture (AffineEndRadiiCaps.firstInput hn)) :
    outputCapFactor d hn z * outputCapDeriv d hn z = -(Real.pi : ℂ) := by
  have hD := outputCapDenominator_ne_zero d hn hz
  have hζ := puncture_zero_ne_zero d
  rw [outputCapFactor, outputCapDeriv]
  field_simp
  linear_combination I_sq

theorem ne_firstInput_of_mem_openDisc {z : ℂ} (hz : z ∈ openDisc) :
    z ≠ d.puncture (AffineEndRadiiCaps.firstInput hn) := by
  rintro rfl
  have h := mem_ball_zero_iff.1 hz
  have h1 : ‖d.puncture (AffineEndRadiiCaps.firstInput hn)‖ = 1 :=
    mem_sphere_zero_iff_norm.1 (d.puncture_mem_discBoundary _)
  rw [h1] at h
  exact lt_irrefl _ h

/-- **The half-plane chart of the output cap domain** `D̄ \ {ζ₁}`. -/
@[expose] def outputCapChart : CapChart (outputCapDomain d hn) where
  toFun := outputCapCoord d hn
  invFun := outputCapInv d hn
  deriv := outputCapDeriv d hn
  invDeriv := outputCapInvDeriv d hn
  measurable := by
    have hf : outputCapCoord d hn = fun w ↦ -(1 - (d.puncture 0)⁻¹ * w) /
        (I * (1 + (d.puncture 0)⁻¹ * w) - (affineOutputAnchor d hn : ℂ) *
          (1 - (d.puncture 0)⁻¹ * w)) := by
      funext w
      rw [outputCapCoord, outputCapDenominator, outputFrame_apply']
    rw [hf]
    fun_prop
  inv_measurable := by
    unfold outputCapInv outputCapInvNum outputCapInvDen
    fun_prop
  im_nonneg _ hz := outputCapCoord_im_nonneg d hn ((mem_capDomain_surface.1 hz).1)
  inv_mem _ hu := outputCapInv_mem d hn hu
  left_inv _ hz := outputCapInv_outputCapCoord d hn (ne_firstInput_of_mem hz)
  right_inv _ hu := outputCapCoord_outputCapInv d hn hu
  im_pos z hz := by
    rw [outputCapCoord_im_eq, outputFrame_apply', normSq_inv_puncture_mul]
    have hn' : ‖z‖ < 1 := mem_ball_zero_iff.1 hz
    refine div_pos ?_ (normSq_pos.2 (outputCapDenominator_ne_zero d hn
      (ne_firstInput_of_mem_openDisc d hn hz)))
    nlinarith [norm_nonneg z]
  inv_mem_openDisc u hu := by
    rw [mem_ball_zero_iff]
    have h := norm_outputCapInv_sq d hn hu.le
    have hM := normSq_pos.2 (outputCapInvDen_ne_zero d hn hu.le)
    have : ‖outputCapInv d hn u‖ ^ 2 < 1 := by
      rw [h]
      have : 0 < 4 * u.im / normSq (outputCapInvDen d hn u) := by positivity
      linarith
    nlinarith [norm_nonneg (outputCapInv d hn u)]
  im_eq_zero z _ hb := by
    rw [outputCapCoord_im_eq, outputFrame_apply', normSq_inv_puncture_mul,
      mem_sphere_zero_iff_norm.1 hb]
    simp
  inv_mem_boundary u hu := by
    rw [mem_sphere_zero_iff_norm]
    have h := norm_outputCapInv_sq d hn hu.ge
    rw [hu, mul_zero, zero_div, sub_zero] at h
    have h0 := norm_nonneg (outputCapInv d hn u)
    nlinarith
  contDiffAt _ hz := outputCapCoord_contDiffAt d hn (ne_firstInput_of_mem hz)
  inv_contDiffAt _ hu := contDiffAt_outputCapInv d hn hu
  hasDerivAt z hz := hasDerivAt_outputCapCoord d hn (ne_firstInput_of_mem_openDisc d hn hz)
  inv_hasDerivAt _ hu := hasDerivAt_outputCapInv d hn hu.le

theorem outputCapChart_toFun : (outputCapChart d hn).toFun = outputCapCoord d hn := rfl

theorem outputCapChart_factor {z : ℂ} (hz : z ∈ openDisc) :
    outputCapFactor d hn z * (outputCapChart d hn).deriv z = -(Real.pi : ℂ) :=
  outputCapFactor_mul_outputCapDeriv d hn (ne_firstInput_of_mem_openDisc d hn hz)

end OutputChart

end JainFirst.Unconditional.Polygon.Caps.Degree
