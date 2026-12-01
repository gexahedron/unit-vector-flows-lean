module

public import JainFirst.Unconditional.Polygon.Caps.InputCapData
import all JainFirst.Unconditional.Polygon.Caps.CapDomain
import all JainFirst.NativeInterface.V2.AffineEndDifferential
import all JainFirst.NativeInterface.V2.AffineCylindricalSourceFrame
import all JainFirst.NativeInterface.V2.AffinePolygonSobolev
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.NativeInterface.V2.OneNodePlumbing
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.Cards.ClassInvariantAsymptotics

/-!
# The Sobolev datum of the cap of the output end

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §8h–i ((8.15): cylindrical weighted norms on
strip-like ends) for the half-plane cap `H` of §11g and (11.39), at the output end of a polygon with
end radii `R`. The output cap lives on `outputCapDomain d hn` (`D̄ \ {ζ₁}`) with the end
`outputCapEnd R`: `(s, t) ↦ R.strip 0 (-s, 1 - t)` for `s ≤ 0` (the polygon output chart read
backwards, `w ↦ -w + i`). Its filled point is the polygon output `ζ₀`, where the polygon half-plane
coordinate `W` is infinite; the cap coordinate is

  `outputCapCoord z = -(1 - v) / (I (1 + v) - c₀ (1 - v))`,  `v = ζ₀⁻¹ z`,  `c₀ = affineOutputAnchor`,

which equals `-1 / (W - c₀)` off `ζ₀`, vanishes at `ζ₀`, is smooth on `D̄ \ {ζ₁}` with nonnegative
imaginary part, and equals `R.output⁻¹ · stripExp (s, t)` at `R.strip 0 (-s, 1 - t)`. The factor is
`outputCapFactor z = ζ₀ (π I / 2) (I (1 + v) - c₀ (1 - v))²`, with
`outputCapFactor · outputCapCoord = -cylindricalEndVector 0` on the polygon chart.

* `outputCapSobolevData_valid`: `SobolevData.Valid` on the output cap surface.
* `outputCapSobolevData_cylindrical`: the cylindrical normalization on the output cap end.
* `outputCapSobolevData_eq_polygon_reflect`: on the output neck (`1 ≤ -s ≤ L`) the cap datum is the
  polygon datum up to the jet reflection: first and second vectors change sign, density and weight
  agree.
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.Floer.UnaryStrip JainFirst.Floer.CayleyEnds
  JainFirst.NativeInterface JainFirst.NativeInterface.V2 JainFirst.NativeInterface.V2.MarkedAffineSplice
open AffineEndRadiiCaps

variable {n : ℕ}

/-- The denominator `I (1 + v) - c₀ (1 - v)` of the output cap coordinate, `v = ζ₀⁻¹ z`. -/
@[expose] def outputCapDenominator (d : Domain n) (hn : 1 ≤ n) (z : ℂ) : ℂ :=
  I * (1 + (outputFrame d).toFun z) - (affineOutputAnchor d hn : ℂ) * (1 - (outputFrame d).toFun z)

/-- **The half-plane coordinate of the output cap**, `= -1 / (W - c₀)` off `ζ₀`. -/
@[expose] def outputCapCoord (d : Domain n) (hn : 1 ≤ n) (z : ℂ) : ℂ :=
  -(1 - (outputFrame d).toFun z) / outputCapDenominator d hn z

/-- The factor with `outputCapFactor · outputCapCoord = ∂ₛ` of the output cap chart. -/
@[expose] def outputCapFactor (d : Domain n) (hn : 1 ≤ n) (z : ℂ) : ℂ :=
  d.puncture 0 * ((Real.pi : ℂ) * I / 2) * outputCapDenominator d hn z ^ 2

theorem outputFrame_apply' (d : Domain n) (z : ℂ) : (outputFrame d).toFun z = (d.puncture 0)⁻¹ * z :=
  DomainTree.outputFrame_toFun_eq d z

theorem puncture_zero_ne_zero (d : Domain n) : d.puncture 0 ≠ 0 := by
  change Complex.exp _ ≠ 0
  exact Complex.exp_ne_zero _

theorem norm_puncture_zero (d : Domain n) : ‖d.puncture 0‖ = 1 := by
  have h := d.puncture_mem_discBoundary 0
  rwa [discBoundary, mem_sphere_zero_iff_norm] at h

theorem contDiff_outputFrame (d : Domain n) : ContDiff ℝ ∞ (outputFrame d).toFun := by
  have h : (outputFrame d).toFun = fun z ↦ (d.puncture 0)⁻¹ * z := funext (outputFrame_apply' d)
  rw [h]
  exact contDiff_const.mul contDiff_id

theorem contDiff_outputCapDenominator (d : Domain n) (hn : 1 ≤ n) :
    ContDiff ℝ ∞ (outputCapDenominator d hn) :=
  (contDiff_const.mul (contDiff_const.add (contDiff_outputFrame d))).sub
    (contDiff_const.mul (contDiff_const.sub (contDiff_outputFrame d)))

theorem contDiff_outputCapFactor (d : Domain n) (hn : 1 ≤ n) :
    ContDiff ℝ ∞ (outputCapFactor d hn) :=
  contDiff_const.mul ((contDiff_outputCapDenominator d hn).pow 2)

/-- The denominator vanishes only at the first input `ζ₁`. -/
theorem outputCapDenominator_ne_zero (d : Domain n) (hn : 1 ≤ n) {z : ℂ}
    (hz : z ≠ d.puncture (AffineEndRadiiCaps.firstInput hn)) : outputCapDenominator d hn z ≠ 0 := by
  intro h
  set c : ℂ := (affineOutputAnchor d hn : ℂ)
  have hcI : c + I ≠ 0 := by
    intro h0
    have := congrArg Complex.im h0
    simp [c] at this
  have hv : (outputFrame d).toFun z = (c - I) / (c + I) := by
    rw [eq_div_iff hcI]
    unfold outputCapDenominator at h
    linear_combination h
  have h1 : (outputFrame d).toFun (d.puncture (AffineEndRadiiCaps.firstInput hn)) =
      (c - I) / (c + I) := by
    rw [AffineEndRadiiCaps.firstInput, outputFrame_input]
    rfl
  apply hz
  have h2 := hv.trans h1.symm
  rw [outputFrame_apply', outputFrame_apply'] at h2
  exact mul_left_cancel₀ (inv_ne_zero (puncture_zero_ne_zero d)) h2

theorem outputCapCoord_contDiffAt (d : Domain n) (hn : 1 ≤ n) {z : ℂ}
    (hz : z ≠ d.puncture (AffineEndRadiiCaps.firstInput hn)) :
    ContDiffAt ℝ ∞ (outputCapCoord d hn) z := by
  have h := (((contDiff_const (c := (1 : ℂ))).sub (contDiff_outputFrame d)).neg.contDiffAt
    (x := z)).mul
    ((contDiff_outputCapDenominator d hn).contDiffAt.inv (outputCapDenominator_ne_zero d hn hz))
  refine h.congr_of_eventuallyEq (Eventually.of_forall fun w ↦ ?_)
  simp only [outputCapCoord, div_eq_mul_inv, Pi.inv_apply]

/-- The output cap coordinate takes values in the closed upper half-plane on the closed disc. -/
theorem outputCapCoord_im_nonneg (d : Domain n) (hn : 1 ≤ n) {z : ℂ} (hz : z ∈ closedDisc) :
    0 ≤ (outputCapCoord d hn z).im := by
  set v := (outputFrame d).toFun z with hvdef
  set c : ℝ := affineOutputAnchor d hn
  have hv : v.re ^ 2 + v.im ^ 2 ≤ 1 := by
    have hn1 : ‖v‖ ≤ 1 := by
      rw [hvdef, outputFrame_apply', norm_mul, norm_inv, norm_puncture_zero, inv_one, one_mul]
      simpa [closedDisc] using hz
    have h2 : ‖v‖ ^ 2 = v.re ^ 2 + v.im ^ 2 := by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      ring
    nlinarith [norm_nonneg v]
  unfold outputCapCoord
  rw [Complex.div_im, ← sub_div]
  apply div_nonneg _ (Complex.normSq_nonneg _)
  simp only [outputCapDenominator, ← hvdef, neg_re, neg_im, sub_re, sub_im, one_re, one_im,
    add_re, add_im, mul_re, mul_im, I_re, I_im, ofReal_re, ofReal_im]
  nlinarith

/-- Off `ζ₀` the output cap coordinate is `-1 / (W - c₀)`. -/
theorem outputCapCoord_eq (d : Domain n) (hn : 1 ≤ n) {z : ℂ} (hz : (outputFrame d).toFun z ≠ 1) :
    outputCapCoord d hn z = -1 / (outputHalfPlaneCoordinate d z - affineOutputAnchor d hn) := by
  set v := (outputFrame d).toFun z with hvdef
  have h1 : 1 - v ≠ 0 := sub_ne_zero.2 (Ne.symm hz)
  have hW : outputHalfPlaneCoordinate d z = I * (1 + v) / (1 - v) := rfl
  set D := I * (1 + v) - (affineOutputAnchor d hn : ℂ) * (1 - v) with hDdef
  have key : I * (1 + v) / (1 - v) - (affineOutputAnchor d hn : ℂ) = D / (1 - v) := by
    rw [hDdef]
    field_simp
  rw [hW, outputCapCoord, outputCapDenominator, ← hvdef, ← hDdef, key, div_div_eq_mul_div,
    neg_one_mul]

theorem stripExp_mul_reflect (s t : ℝ) : stripExp s t * stripExp (-s) (1 - t) = -1 := by
  simp only [stripExp, Floer.stripPoint, neg_mul_neg, ← Complex.exp_add]
  have h : -(Real.pi : ℂ) * ((s : ℂ) + (t : ℂ) * I) + -(Real.pi : ℂ) * (((-s : ℝ) : ℂ) +
      ((1 - t : ℝ) : ℂ) * I) = -((Real.pi : ℂ) * I) := by
    push_cast
    ring
  rw [h, Complex.exp_neg_pi_mul_I]

variable {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

theorem center_zero : (R.center 0 : ℂ) = (affineOutputAnchor d hn : ℂ) := by
  simp only [AffineEndRadii.center, Fin.cases_zero]

theorem radius_zero : R.radius 0 = R.output := by
  simp only [AffineEndRadii.radius, Fin.cases_zero]

/-- The output cap coordinate on the reflected output chart. -/
theorem outputCapCoord_strip {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    outputCapCoord d hn (R.strip 0 (-p.1, 1 - p.2)) = (R.output : ℂ)⁻¹ * stripExp p.1 p.2 := by
  have hq : ((-p.1, 1 - p.2) : ℝ × ℝ) ∈ closedStrip :=
    ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hne : (outputFrame d).toFun (R.strip 0 (-p.1, 1 - p.2)) ≠ 1 := by
    intro h
    have h' := congrArg (outputFrame d).invFun (h.trans (outputFrame_output d).symm)
    rw [(outputFrame d).inverse.1 (strip_mem_closedDisc R 0 hq),
      (outputFrame d).inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary 0))] at h'
    exact strip_ne_puncture_zero R 0 hq h'
  rw [outputCapCoord_eq d hn hne, R.strip_coordinate 0 hq, ← center_zero R, add_sub_cancel_left,
    radius_zero]
  have hr : (R.output : ℂ) ≠ 0 := ofReal_ne_zero.2 (R.radius_pos 0).ne'
  have hm := stripExp_mul_reflect p.1 p.2
  have hs : stripExp (-p.1) (1 - p.2) ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hm
    norm_num at hm
  field_simp
  linear_combination -hm

/-- **The factor times the coordinate is minus the polygon end vector** at every point of the
polygon output chart (any point off `ζ₀` and `ζ₁`). -/
theorem outputCapFactor_mul_coord {z : ℂ} (hz0 : (outputFrame d).toFun z ≠ 1)
    (hz1 : z ≠ d.puncture (AffineEndRadiiCaps.firstInput hn)) :
    outputCapFactor d hn z * outputCapCoord d hn z = -R.cylindricalEndVector 0 z := by
  set v := (outputFrame d).toFun z with hvdef
  have h1 : 1 - v ≠ 0 := sub_ne_zero.2 (Ne.symm hz0)
  have hD : outputCapDenominator d hn z ≠ 0 := outputCapDenominator_ne_zero d hn hz1
  have hW : outputHalfPlaneCoordinate d z = I * (1 + v) / (1 - v) := rfl
  have hWI : I * (1 + v) / (1 - v) + I ≠ 0 := by
    rw [div_add' _ _ _ h1]
    refine div_ne_zero ?_ h1
    have : I * (1 + v) + I * (1 - v) = 2 * I := by ring
    rw [this]
    exact mul_ne_zero two_ne_zero I_ne_zero
  set D := outputCapDenominator d hn z with hDdef
  have hDv : D = I * (1 + v) - (affineOutputAnchor d hn : ℂ) * (1 - v) := rfl
  have hWI' : I * (1 + v) / (1 - v) + I = 2 * I / (1 - v) := by
    field_simp
    ring
  have hWc : I * (1 + v) / (1 - v) - (affineOutputAnchor d hn : ℂ) = D / (1 - v) := by
    rw [hDv]
    field_simp
  rw [AffineEndRadii.cylindricalEndVector, cylindricalFactor, hW, center_zero, hWI', hWc,
    outputCapFactor, outputCapCoord, ← hvdef, ← hDdef]
  field_simp
  linear_combination (-(d.puncture 0)) * I_sq

/-- **The Sobolev datum of the output cap.** -/
@[expose] def outputCapSobolevData (L δ : ℝ) : SobolevData :=
  capSobolevData (outputCapCoord d hn) (outputCapFactor d hn) 0 (R.output)⁻¹ L δ
    (outputCapDomain d hn).surface

theorem outputCapSobolevData_second (L δ : ℝ) (z : ℂ) :
    (outputCapSobolevData R L δ).second z = I * (outputCapSobolevData R L δ).first z := rfl

theorem outputCapSobolevData_density_of_mem (L δ : ℝ) {z : ℂ}
    (hz : z ∈ (outputCapDomain d hn).surface) :
    (outputCapSobolevData R L δ).density z =
      ENNReal.ofReal ((normSq ((outputCapSobolevData R L δ).first z))⁻¹) :=
  capSobolevData_density_of_mem hz

theorem ne_firstInput_of_mem {z : ℂ} (hz : z ∈ (outputCapDomain d hn).surface) :
    z ≠ d.puncture (AffineEndRadiiCaps.firstInput hn) := by
  rw [outputCapDomain, mem_capDomain_surface] at hz
  exact hz.2

theorem outputCapFactor_ne_zero {z : ℂ} (hz : z ≠ d.puncture (AffineEndRadiiCaps.firstInput hn)) :
    outputCapFactor d hn z ≠ 0 := by
  unfold outputCapFactor
  refine mul_ne_zero (mul_ne_zero (puncture_zero_ne_zero d) ?_)
    (pow_ne_zero _ (outputCapDenominator_ne_zero d hn hz))
  refine div_ne_zero (mul_ne_zero (ofReal_ne_zero.2 Real.pi_ne_zero) I_ne_zero) two_ne_zero

theorem outputCapSobolevData_first_ne_zero (L δ : ℝ) {z : ℂ}
    (hz : z ∈ (outputCapDomain d hn).surface) : (outputCapSobolevData R L δ).first z ≠ 0 :=
  capFirst_ne_zero (inv_pos.2 (R.radius_pos 0)) (outputCapFactor_ne_zero (ne_firstInput_of_mem hz))
    (outputCapCoord_im_nonneg d hn ((mem_capDomain_surface.1 hz).1))

/-- **Validity of the output cap datum** on the output cap surface (the filled point `ζ₀` is an
ordinary point). -/
theorem outputCapSobolevData_valid {L : ℝ} (hL : 0 ≤ L) (δ : ℝ) :
    (outputCapSobolevData R L δ).Valid (outputCapDomain d hn) := by
  apply capSobolevData_valid _ (inv_pos.2 (R.radius_pos 0)) hL
  · exact fun z hz ↦ outputCapCoord_contDiffAt d hn (ne_firstInput_of_mem hz)
  · exact fun z _ ↦ (contDiff_outputCapFactor d hn).contDiffAt
  · exact fun z hz ↦ outputCapCoord_im_nonneg d hn ((mem_capDomain_surface.1 hz).1)
  · exact fun z hz ↦ outputCapFactor_ne_zero (ne_firstInput_of_mem hz)

theorem outputFrame_strip_ne_one {q : ℝ × ℝ} (hq : q ∈ closedStrip) :
    (outputFrame d).toFun (R.strip 0 q) ≠ 1 := by
  intro h
  have h' := congrArg (outputFrame d).invFun (h.trans (outputFrame_output d).symm)
  rw [(outputFrame d).inverse.1 (strip_mem_closedDisc R 0 hq),
    (outputFrame d).inverse.1 (sphere_subset_closedBall (d.puncture_mem_discBoundary 0))] at h'
  exact strip_ne_puncture_zero R 0 hq h'

/-- On the reflected output chart with `s ≤ L + 1` the output cap frame is `-cylindricalEndVector 0`
and the weight is `exp (δ · capProfile L s)`. -/
theorem outputCapSobolevData_on_strip {L δ : ℝ} {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    (p.1 ≤ L + 1 → (outputCapSobolevData R L δ).first (R.strip 0 (-p.1, 1 - p.2)) =
      -R.cylindricalEndVector 0 (R.strip 0 (-p.1, 1 - p.2))) ∧
      (outputCapSobolevData R L δ).weight (R.strip 0 (-p.1, 1 - p.2)) =
        Real.exp (δ * capProfile L p.1) := by
  have hq : ((-p.1, 1 - p.2) : ℝ × ℝ) ∈ closedStrip :=
    ⟨by linarith [hp.2], by linarith [hp.1]⟩
  have hW : outputCapCoord d hn (R.strip 0 (-p.1, 1 - p.2)) =
      ((0 : ℝ) : ℂ) + ((R.output⁻¹ : ℝ) : ℂ) * stripExp p.1 p.2 := by
    rw [outputCapCoord_strip R hp]
    push_cast
    ring
  have hpos : 0 < R.output := by
    rw [← radius_zero R]
    exact R.radius_pos 0
  obtain ⟨h1, h2⟩ := capSobolevData_on_strip (Wc := outputCapCoord d hn) (dz := outputCapFactor d hn)
    (r := R.output⁻¹) (L := L) (δ := δ) (Sf := (outputCapDomain d hn).surface) (inv_pos.2 hpos) hW
  refine ⟨fun hs ↦ ?_, h2⟩
  unfold outputCapSobolevData
  rw [h1 hs, ofReal_zero, sub_zero]
  exact outputCapFactor_mul_coord R (outputFrame_strip_ne_one R hq) (strip_zero_ne_firstInput R hq)

theorem outputCapEnd_eventuallyEq {p : ℝ × ℝ} (hp : p ∈ openStrip) :
    (outputCapEnd R).toFun =ᶠ[𝓝 p] R.strip 0 ∘ stripReflect := by
  have hO : IsOpen (openStrip : Set (ℝ × ℝ)) := isOpen_Ioo.preimage continuous_snd
  filter_upwards [hO.mem_nhds hp] with q hq
  exact outputCapEnd_apply R (Ioo_subset_Icc_self hq)

/-- **Cylindrical normalization on the output cap end** (the analogue of `CylindricalOnEnds`). -/
theorem outputCapSobolevData_cylindrical {L : ℝ} (hL : 0 ≤ L) (δ : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ interior (endHalfStrip true)) :
    let e := (outputCapEnd R).toFun
    (outputCapSobolevData R L δ).first (e p) = fderiv ℝ e p (1, 0) ∧
      (outputCapSobolevData R L δ).second (e p) = fderiv ℝ e p (0, 1) ∧
      (outputCapSobolevData R L δ).density (e p) * ENNReal.ofReal (‖fderiv ℝ e p (1, 0)‖ ^ 2) = 1 ∧
      (outputCapSobolevData R L δ).weight (e p) = Real.exp (δ * |p.1|) := by
  intro e
  have hpi : p.1 < 0 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := (mem_interior_endHalfStrip_iff true p).mp hp
  have hpO : p ∈ openStrip := hpi.2
  have hpC : p ∈ closedStrip := Ioo_subset_Icc_self hpO
  set q : ℝ × ℝ := stripReflect p with hqdef
  have hqC : q ∈ closedStrip := stripReflect_mem_closedStrip hpC
  have he : e p = R.strip 0 (-p.1, 1 - p.2) := outputCapEnd_apply R hpC
  have hzq : R.strip 0 (-p.1, 1 - p.2) = R.strip 0 q := rfl
  obtain ⟨hF, hWt⟩ := outputCapSobolevData_on_strip R (L := L) (δ := δ) hpC
  have hF' := hF (by linarith)
  have hmem : e p ∈ (outputCapDomain d hn).surface := by
    have hpH : p ∈ endHalfStrip (decide ((0 : Fin (0 + 1)) = 0)) := by
      rw [decide_eq_true rfl]
      exact interior_subset hp
    exact (outputCapEnd R).mapsTo_surface hpH
  have hne : R.cylindricalEndVector 0 (R.strip 0 q) ≠ 0 := by
    intro h0
    apply outputCapSobolevData_first_ne_zero R L δ hmem
    rw [he, hF', hzq, h0, neg_zero]
  have hD10 : fderiv ℝ (R.strip 0) q (1, 0) = R.cylindricalEndVector 0 (R.strip 0 q) := by
    rw [strip_fderiv_apply R 0 hqC, equivRealProdCLM_symm_apply]
    simp
  have hdiff : DifferentiableAt ℝ (R.strip 0) q := by
    by_contra h
    rw [fderiv_zero_of_not_differentiableAt h] at hD10
    exact hne (by simpa using hD10.symm)
  have hD : fderiv ℝ e p = (fderiv ℝ (R.strip 0) q).comp (fderiv ℝ stripReflect p) := by
    rw [(outputCapEnd_eventuallyEq R hpO).fderiv_eq]
    exact fderiv_comp p hdiff (contDiff_stripReflect.contDiffAt.differentiableAt (by simp))
  have h10 : fderiv ℝ e p (1, 0) = -R.cylindricalEndVector 0 (R.strip 0 q) := by
    rw [hD, ContinuousLinearMap.comp_apply, fderiv_stripReflect, strip_fderiv_apply R 0 hqC,
      equivRealProdCLM_symm_apply]
    simp
  have h01 : fderiv ℝ e p (0, 1) = I * -R.cylindricalEndVector 0 (R.strip 0 q) := by
    rw [hD, ContinuousLinearMap.comp_apply, fderiv_stripReflect, strip_fderiv_apply R 0 hqC,
      equivRealProdCLM_symm_apply]
    simp
  refine ⟨by rw [he, hF', h10, hzq], ?_, ?_, ?_⟩
  · rw [outputCapSobolevData_second, he, hF', h01, hzq]
  · rw [outputCapSobolevData_density_of_mem R L δ hmem, he, hF', h10,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (normSq_nonneg _)), ← normSq_eq_norm_sq, hzq,
      inv_mul_cancel₀ (normSq_pos.mpr (neg_ne_zero.2 hne)).ne', ENNReal.ofReal_one]
  · rw [he, hWt, capProfile_of_nonpos hL hpi.1.le]

/-- **Agreement with the polygon datum on the output neck, up to the jet reflection.** At a point
`R.strip 0 q` of the polygon output end with `1 ≤ -q.1 ≤ L`, the output cap frame is minus the polygon
frame (the cap end chart is the polygon chart read backwards), and densities and weights agree. -/
theorem outputCapSobolevData_eq_polygon_reflect {L δ : ℝ} {q : ℝ × ℝ} (hq1 : 1 ≤ -q.1)
    (hqL : -q.1 ≤ L) (ht : q.2 ∈ Icc (0 : ℝ) 1) :
    let z := R.strip 0 q
    (outputCapSobolevData R L δ).first z = -(R.polygonSobolevData δ).first z ∧
      (outputCapSobolevData R L δ).second z = -(R.polygonSobolevData δ).second z ∧
      (outputCapSobolevData R L δ).density z = (R.polygonSobolevData δ).density z ∧
      (outputCapSobolevData R L δ).weight z = (R.polygonSobolevData δ).weight z := by
  intro z
  have hqE : q ∈ endHalfStrip (decide ((0 : Fin (n + 1)) = 0)) := by
    rw [decide_eq_true rfl]
    exact ⟨by simp only [↓reduceIte]; linarith, ht⟩
  have hqC : q ∈ closedStrip := ht
  set p : ℝ × ℝ := (-q.1, 1 - q.2) with hpdef
  have hpC : p ∈ closedStrip := ⟨by simp [p]; linarith [ht.2], by simp [p]; linarith [ht.1]⟩
  have hzp : z = R.strip 0 (-p.1, 1 - p.2) := by
    simp only [z, p, neg_neg, sub_sub_cancel]
  have hz : z = (R.chart 0).toFun q := (R.chart_apply 0 hqC).symm
  have hzS : z ∈ d.surface := hz ▸ (R.chart 0).mapsTo_surface hqE
  obtain ⟨hF, hWt⟩ := outputCapSobolevData_on_strip R (L := L) (δ := δ) hpC
  have hfirst : (outputCapSobolevData R L δ).first z = -(R.polygonSobolevData δ).first z := by
    change _ = -R.firstSourceVector z
    rw [hzp, hF (by simp only [p]; linarith), ← hzp, hz, R.firstSourceVector_on_chart 0 hqE]
  have hzC : z ∈ (outputCapDomain d hn).surface := by
    rw [outputCapDomain, mem_capDomain_surface]
    exact ⟨hzS.1, strip_zero_ne_firstInput R hqC⟩
  refine ⟨hfirst, ?_, ?_, ?_⟩
  · rw [outputCapSobolevData_second, hfirst]
    change I * -(R.firstSourceVector z) = -(I * R.firstSourceVector z)
    ring
  · rw [outputCapSobolevData_density_of_mem R L δ hzC, hfirst, Complex.normSq_neg]
    change _ = AffineEndRadii.cylindricalDensity R z
    rw [AffineEndRadii.cylindricalDensity_eq R hzS]
    rfl
  · rw [hzp, hWt, ← hzp, capProfile_of_mem (by simp only [p]; linarith) (by simp only [p]; linarith)]
    change _ = R.cylindricalWeight δ z
    rw [hz, R.cylindricalWeight_on_chart δ 0 hqE, abs_of_nonpos (by linarith)]

end JainFirst.Unconditional.Polygon.Caps
