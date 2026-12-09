module

public import JainFirst.Unconditional.Polygon.Caps.CapDomain
public import JainFirst.Unconditional.Polygon.Caps.CapSobolev
public import JainFirst.NativeInterface.V2.AffinePolygonSobolev
import all JainFirst.NativeInterface.V2.AffineEndDifferential
import all JainFirst.NativeInterface.V2.AffineCylindricalSourceFrame
import all JainFirst.NativeInterface.V2.AffinePolygonSobolev
import all JainFirst.NativeInterface.V2.AffineEdgeRelative
import all JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.Floer.AffineAnchoredEndCharts
import all JainFirst.Floer.Cards.ClassInvariantAsymptotics

/-!
# The Sobolev datum of the cap of an input end

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §8h–i ((8.15): cylindrical weighted norms on
strip-like ends) for the half-plane cap `H` of §11g and (11.39). For an input end `i` of a polygon with
end radii `R`, the cap lives on `inputCapDomain d` (`D̄ \ {ζ₀}`) with the end `inputCapEnd R i`
(`R.strip i` on `{s ≤ 0}`); its datum is `capSobolevData` in the polygon's own half-plane coordinate,
centred at `R.center i` with radius `R.radius i`.

* `inputCapSobolevData_valid`: `SobolevData.Valid` on the cap surface (the filled puncture `ζ_i` is an
  ordinary point).
* `strip_fderiv_apply`: the derivative of `R.strip i` on the WHOLE open strip is
  `v ↦ v · cylindricalEndVector i` (the polygon lemma `chart_fderiv_apply` covers only the end half strip).
* `inputCapSobolevData_cylindrical`: the cylindrical normalization on the cap end (frame = chart frame,
  conformal partner, `density · |first|² = 1`, weight `e^{δ|s|}`), the analogue of `CylindricalOnEnds`.
* `inputCapSobolevData_eq_polygon`: on the neck `1 ≤ s ≤ L` of the input end `i ≠ 0` the cap datum
  coincides with the polygon datum `R.polygonSobolevData δ` (first, second, density, weight).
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

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

/-- The half-plane coordinate depends only on the output puncture. -/
theorem outputHalfPlaneCoordinate_inputCapDomain (z : ℂ) :
    outputHalfPlaneCoordinate (inputCapDomain d) z = outputHalfPlaneCoordinate d z := by
  simp only [outputHalfPlaneCoordinate, DomainTree.outputFrame_toFun_eq]
  rfl

theorem cylindricalFactor_inputCapDomain (w : ℂ) :
    cylindricalFactor (inputCapDomain d) w = cylindricalFactor d w := by
  unfold cylindricalFactor
  rfl

/-- **The Sobolev datum of the cap of end `i`.** -/
def inputCapSobolevData (i : Fin (n + 1)) (L δ : ℝ) : SobolevData :=
  capSobolevData (outputHalfPlaneCoordinate (inputCapDomain d))
    (fun z ↦ cylindricalFactor (inputCapDomain d) (outputHalfPlaneCoordinate (inputCapDomain d) z))
    (R.center i) (R.radius i) L δ (inputCapDomain d).surface

theorem inputCapSobolevData_second (i : Fin (n + 1)) (L δ : ℝ) (z : ℂ) :
    (inputCapSobolevData R i L δ).second z = I * (inputCapSobolevData R i L δ).first z := by
  unfold inputCapSobolevData
  exact capSobolevData_second z

theorem inputCapSobolevData_density_of_mem (i : Fin (n + 1)) (L δ : ℝ) {z : ℂ}
    (hz : z ∈ (inputCapDomain d).surface) :
    (inputCapSobolevData R i L δ).density z =
      ENNReal.ofReal ((normSq ((inputCapSobolevData R i L δ).first z))⁻¹) :=
  capSobolevData_density_of_mem hz

theorem inputCapSobolevData_first_ne_zero (i : Fin (n + 1)) (L δ : ℝ) {z : ℂ}
    (hz : z ∈ (inputCapDomain d).surface) : (inputCapSobolevData R i L δ).first z ≠ 0 := by
  unfold inputCapSobolevData
  rw [capSobolevData_first]
  exact capFirst_ne_zero (Wc := outputHalfPlaneCoordinate (inputCapDomain d))
    (dz := fun z ↦ cylindricalFactor (inputCapDomain d) (outputHalfPlaneCoordinate (inputCapDomain d) z))
    (c := R.center i) (L := L) (R.radius_pos i)
    (cylindricalFactor_ne_zero (inputCapDomain d) (outputHalfPlaneCoordinate_im_nonneg _ hz))
    (outputHalfPlaneCoordinate_im_nonneg _ hz)

theorem inputCapSobolevData_valid (i : Fin (n + 1)) {L : ℝ} (hL : 0 ≤ L) (δ : ℝ) :
    (inputCapSobolevData R i L δ).Valid (inputCapDomain d) := by
  apply capSobolevData_valid _ (R.radius_pos i) hL
  · exact fun z hz ↦ outputHalfPlaneCoordinate_contDiffAt _ hz
  · exact fun z hz ↦ (cylindricalFactor_contDiffAt _
      (outputHalfPlaneCoordinate_im_nonneg _ hz)).comp z (outputHalfPlaneCoordinate_contDiffAt _ hz)
  · exact fun z hz ↦ outputHalfPlaneCoordinate_im_nonneg _ hz
  · exact fun z hz ↦ cylindricalFactor_ne_zero _ (outputHalfPlaneCoordinate_im_nonneg _ hz)

/-- `R.strip i` is the rotated Cayley image of the centred exponential, on the whole plane. -/
private theorem strip_eq_comp (i : Fin (n + 1)) :
    R.strip i = (AffineEndRadii.rotatedCayley d ∘
      AffineEndRadii.endExponential (R.center i) (R.radius i)) ∘ equivRealProdCLM.symm := by
  funext x
  have hPoint : stripPoint x.1 x.2 = equivRealProdCLM.symm x := by
    simpa using stripPoint_re_im (equivRealProdCLM.symm x)
  simp only [AffineEndRadii.strip, Function.comp_apply, AffineEndRadii.rotatedCayley,
    AffineEndRadii.endExponential, centeredStrip, DomainTree.outputFrame_invFun_eq, stripExp, hPoint,
    mul_neg, sub_eq_add_neg]

/-- **The derivative of the extended end chart on the whole open strip.** -/
theorem strip_fderiv_apply (i : Fin (n + 1)) {p : ℝ × ℝ} (hp : p ∈ closedStrip) (v : ℝ × ℝ) :
    fderiv ℝ (R.strip i) p v = equivRealProdCLM.symm v * R.cylindricalEndVector i (R.strip i p) := by
  have hPoint : stripPoint p.1 p.2 = equivRealProdCLM.symm p := by
    simpa using stripPoint_re_im (equivRealProdCLM.symm p)
  have hW : outputHalfPlaneCoordinate d (R.strip i p) =
      AffineEndRadii.endExponential (R.center i) (R.radius i) (equivRealProdCLM.symm p) := by
    rw [R.strip_coordinate i hp]
    simp only [AffineEndRadii.endExponential, stripExp, hPoint, mul_neg, sub_eq_add_neg]
  have hw : 0 ≤ (AffineEndRadii.endExponential (R.center i) (R.radius i)
      (equivRealProdCLM.symm p)).im := by
    rw [← hW, R.strip_coordinate i hp]
    simpa only [add_im, ofReal_im, mul_im, ofReal_re, zero_mul, add_zero, zero_add] using
      mul_nonneg (R.radius_pos i).le (stripExp_im_nonneg hp)
  have hF := (AffineEndRadii.hasDerivAt_rotatedCayley d
    (TauCeti.add_I_ne_zero_of_im_nonneg hw)).comp (equivRealProdCLM.symm p)
    (AffineEndRadii.hasDerivAt_endExponential (R.center i) (R.radius i) (equivRealProdCLM.symm p))
  have h := (hF.hasFDerivAt.restrictScalars ℝ).comp p equivRealProdCLM.symm.hasFDerivAt
  have hfd := h.fderiv
  rw [← strip_eq_comp R i] at hfd
  rw [hfd, AffineEndRadii.cylindricalEndVector, hW, cylindricalFactor]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.coe_restrictScalars',
    ContinuousLinearMap.toSpanSingleton_apply, smul_eq_mul, ContinuousLinearEquiv.coe_coe]
  ring

/-- The cap coordinate of the extended end chart is the centred strip. -/
theorem inputCapCoord_strip (i : Fin (n + 1)) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    outputHalfPlaneCoordinate (inputCapDomain d) (R.strip i p) =
      (R.center i : ℂ) + (R.radius i : ℂ) * stripExp p.1 p.2 := by
  rw [outputHalfPlaneCoordinate_inputCapDomain, R.strip_coordinate i hp]

/-- On the extended chart with `s ≤ L + 1` the cap frame is the chart frame, and the weight is
`exp (δ · capProfile L s)`. -/
theorem inputCapSobolevData_on_strip (i : Fin (n + 1)) {L δ : ℝ} {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    (p.1 ≤ L + 1 → (inputCapSobolevData R i L δ).first (R.strip i p) =
      R.cylindricalEndVector i (R.strip i p)) ∧
      (inputCapSobolevData R i L δ).weight (R.strip i p) = Real.exp (δ * capProfile L p.1) := by
  obtain ⟨h1, h2⟩ := capSobolevData_on_strip (Wc := outputHalfPlaneCoordinate (inputCapDomain d))
    (dz := fun z ↦ cylindricalFactor (inputCapDomain d) (outputHalfPlaneCoordinate (inputCapDomain d) z))
    (L := L) (δ := δ) (Sf := (inputCapDomain d).surface) (R.radius_pos i) (inputCapCoord_strip R i hp)
  refine ⟨fun hs ↦ ?_, h2⟩
  rw [inputCapSobolevData, h1 hs, AffineEndRadii.cylindricalEndVector,
    outputHalfPlaneCoordinate_inputCapDomain, cylindricalFactor_inputCapDomain]

theorem inputCapEnd_eventuallyEq (i : Fin (n + 1)) {p : ℝ × ℝ} (hp : p ∈ openStrip) :
    (inputCapEnd R i).toFun =ᶠ[𝓝 p] R.strip i := by
  have hO : IsOpen (openStrip : Set (ℝ × ℝ)) := isOpen_Ioo.preimage continuous_snd
  filter_upwards [hO.mem_nhds hp] with q hq
  exact inputCapEnd_apply R i (Ioo_subset_Icc_self hq)

/-- **Cylindrical normalization on the cap end** (the analogue of `CylindricalOnEnds`). -/
theorem inputCapSobolevData_cylindrical (i : Fin (n + 1)) {L : ℝ} (hL : 0 ≤ L) (δ : ℝ)
    {p : ℝ × ℝ} (hp : p ∈ interior (endHalfStrip true)) :
    let e := (inputCapEnd R i).toFun
    (inputCapSobolevData R i L δ).first (e p) = fderiv ℝ e p (1, 0) ∧
      (inputCapSobolevData R i L δ).second (e p) = fderiv ℝ e p (0, 1) ∧
      (inputCapSobolevData R i L δ).density (e p) * ENNReal.ofReal (‖fderiv ℝ e p (1, 0)‖ ^ 2) = 1 ∧
      (inputCapSobolevData R i L δ).weight (e p) = Real.exp (δ * |p.1|) := by
  intro e
  have hpi : p.1 < 0 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := (mem_interior_endHalfStrip_iff true p).mp hp
  have hpO : p ∈ openStrip := hpi.2
  have hpC : p ∈ closedStrip := Ioo_subset_Icc_self hpO
  have hs : p.1 ≤ 0 := hpi.1.le
  have he : e p = R.strip i p := inputCapEnd_apply R i hpC
  have hD : fderiv ℝ e p = fderiv ℝ (R.strip i) p := (inputCapEnd_eventuallyEq R i hpO).fderiv_eq
  obtain ⟨hF, hWt⟩ := inputCapSobolevData_on_strip R i (L := L) (δ := δ) hpC
  have hF' := hF (by linarith)
  have h10 : fderiv ℝ e p (1, 0) = R.cylindricalEndVector i (R.strip i p) := by
    rw [hD, strip_fderiv_apply R i hpC, equivRealProdCLM_symm_apply]
    simp
  have h01 : fderiv ℝ e p (0, 1) = I * R.cylindricalEndVector i (R.strip i p) := by
    rw [hD, strip_fderiv_apply R i hpC, equivRealProdCLM_symm_apply]
    simp
  have hpH : p ∈ endHalfStrip (decide ((0 : Fin (0 + 1)) = 0)) := by
    rw [decide_eq_true rfl]
    exact interior_subset hp
  have hmem : e p ∈ (inputCapDomain d).surface :=
    (inputCapEnd R i).mapsTo_surface hpH
  have hmem' : R.strip i p ∈ (inputCapDomain d).surface := he ▸ hmem
  have hne : R.cylindricalEndVector i (R.strip i p) ≠ 0 := by
    rw [← hF']
    exact inputCapSobolevData_first_ne_zero R i L δ hmem'
  refine ⟨by rw [he, hF', h10], ?_, ?_, ?_⟩
  · rw [inputCapSobolevData_second, he, hF', h01]
  · rw [inputCapSobolevData_density_of_mem R i L δ hmem, he, hF', h10,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (normSq_nonneg _)), ← normSq_eq_norm_sq,
      inv_mul_cancel₀ (normSq_pos.mpr hne).ne', ENNReal.ofReal_one]
  · rw [he, hWt, capProfile_of_nonpos hL hs]

/-- **Agreement with the polygon datum on the neck** of an input end. -/
theorem inputCapSobolevData_eq_polygon (i : Fin (n + 1)) (hi : i ≠ 0) {L δ : ℝ}
    {p : ℝ × ℝ} (hp1 : 1 ≤ p.1) (hpL : p.1 ≤ L) (ht : p.2 ∈ Icc (0 : ℝ) 1) :
    let z := R.strip i p
    (inputCapSobolevData R i L δ).first z = (R.polygonSobolevData δ).first z ∧
      (inputCapSobolevData R i L δ).second z = (R.polygonSobolevData δ).second z ∧
      (inputCapSobolevData R i L δ).density z = (R.polygonSobolevData δ).density z ∧
      (inputCapSobolevData R i L δ).weight z = (R.polygonSobolevData δ).weight z := by
  intro z
  have hpE : p ∈ endHalfStrip (decide (i = 0)) := by
    simp only [hi, decide_false]
    refine ⟨?_, ht⟩
    simp only [Bool.false_eq_true, ↓reduceIte]
    linarith
  have hpC : p ∈ closedStrip := ht
  have hz : z = (R.chart i).toFun p := (R.chart_apply i hpC).symm
  have hzS : z ∈ d.surface := hz ▸ (R.chart i).mapsTo_surface hpE
  obtain ⟨hF, hWt⟩ := inputCapSobolevData_on_strip R i (L := L) (δ := δ) hpC
  have hfirst : (inputCapSobolevData R i L δ).first z = (R.polygonSobolevData δ).first z := by
    change _ = R.firstSourceVector z
    rw [hF (by linarith), hz, R.firstSourceVector_on_chart i hpE, R.chart_apply i hpC]
  have hzC : z ∈ (inputCapDomain d).surface := by
    rw [inputCapDomain, mem_capDomain_surface]
    exact ⟨hzS.1, fun h ↦ hzS.2 ⟨0, h.symm⟩⟩
  refine ⟨hfirst, ?_, ?_, ?_⟩
  · rw [inputCapSobolevData_second, hfirst]
    rfl
  · rw [inputCapSobolevData_density_of_mem R i L δ hzC, hfirst]
    change _ = AffineEndRadii.cylindricalDensity R z
    rw [AffineEndRadii.cylindricalDensity_eq R hzS]
    rfl
  · rw [hWt, capProfile_of_mem hp1 hpL]
    change _ = R.cylindricalWeight δ z
    rw [hz, R.cylindricalWeight_on_chart δ i hpE, abs_of_nonneg (by linarith)]

end JainFirst.Unconditional.Polygon.Caps
