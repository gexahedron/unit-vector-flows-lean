module

public import JainFirst.Unconditional.Polygon.Caps.Excision.StripCapEnds

/-!
# Cylindrical data of the shifted cap ends (node `linear-excision`, caps ↔ strips)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §11c (11.9), §11g, weighted norms (8.15)–(8.18). On the
shifted cap end (`StripCapEnds.lean`) the cap datum is cylindrical up to its weight: the frame is the chart frame
and `density · |first|² = 1` up to the depth `L + 1`, while the cap weight is `e^{δ capProfile L s}`. The datum with
the weight replaced by the cylindrical weight `e^{δ|s − σ|}` of the shifted end satisfies `CylindricalOnEnds`, and the
two weights differ by a bounded factor.

* `shiftedInputCapWeight`, `shiftedInputCapData R i L δ σ = withWeight (inputCapSobolevData R i L δ) …`,
  `shiftedInputCapData_valid`, `shiftedInputCapData_cylindrical (σ ≤ L + 1)`;
* `shiftedOutputCapWeight`, `shiftedOutputCapData`, `…_valid`, `…_cylindrical`;
* `inputCapWeight_ratio_le`, `outputCapWeight_ratio_le`: on the open disc both ratios of the two weights are
  bounded by `exp(|δ| (σ + 2L + 2))`; `memLp_top_weightRatio` (generic).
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
open JainFirst.NativeInterface.PolygonEndLocalization (endInterior mem_endInterior_iff)

/-- **The profile bound**: `|capProfile 0 (s − σ) − capProfile L s| ≤ σ + 2L + 2`. -/
theorem abs_capProfile_shift_sub_le {L σ : ℝ} (hL : 0 ≤ L) (hσ : 0 ≤ σ) (s : ℝ) :
    |capProfile 0 (s - σ) - capProfile L s| ≤ σ + 2 * L + 2 := by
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

theorem exp_mul_le_of_abs_le {δ x B : ℝ} (h : |x| ≤ B) : Real.exp (δ * x) ≤ Real.exp (|δ| * B) := by
  apply Real.exp_le_exp.2
  calc δ * x ≤ |δ * x| := le_abs_self _
    _ = |δ| * |x| := abs_mul _ _
    _ ≤ |δ| * B := mul_le_mul_of_nonneg_left h (abs_nonneg _)

/-- **Bounded weight ratios are essentially bounded multipliers.** -/
theorem memLp_top_weightRatio {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W] {n : ℕ}
    {d : Domain n} {S : SobolevData} (hS : S.Valid d) {w : ℂ → ℝ} (hw : ContinuousOn w d.surface)
    {B : ℝ} (hB : ∀ z ∈ openDisc, |w z / S.weight z| ≤ B) :
    MemLp (fun z ↦ (w z / S.weight z) • ContinuousLinearMap.id ℝ W) ∞ S.measure := by
  have hsurf := DiscBoundaryExpansion.openDisc_subset_surface d
  have hcont : ContinuousOn (fun z ↦ (w z / S.weight z) • ContinuousLinearMap.id ℝ W)
      openDisc := by
    refine ((hw.mono hsurf).div (hS.2.2.1.continuousOn.mono hsurf) fun z hz ↦
      (hS.2.2.2.2.2 z (hsurf hz)).1.ne').smul continuousOn_const
  have hm : AEStronglyMeasurable (fun z ↦ (w z / S.weight z) • ContinuousLinearMap.id ℝ W)
      S.measure :=
    (hcont.aestronglyMeasurable isOpen_ball.measurableSet).mono_ac
      (polygonMeasure_absolutelyContinuous_disc S)
  refine memLp_top_of_bound hm B ?_
  filter_upwards [ae_mem_polygonOpenDisc S] with z hz
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (hB z hz)

section Data

variable {n : ℕ} {d : Domain n} {hn : 1 ≤ n} (R : AffineEndRadii d hn)

/-! ### Input caps -/

/-- The cylindrical weight `e^{δ|s − σ|}` of the shifted input cap end (constant near the filled point). -/
@[expose] def shiftedInputCapWeight (i : Fin (n + 1)) (δ σ : ℝ) (z : ℂ) : ℝ :=
  Real.exp (δ * capWeightExponent (R.center i) (R.radius i * Real.exp (-Real.pi * σ)) 0
    (outputHalfPlaneCoordinate (inputCapDomain d) z))

/-- **The input cap datum with the cylindrical weight of the shifted end.** -/
@[expose] def shiftedInputCapData (i : Fin (n + 1)) (L δ σ : ℝ) : SobolevData :=
  withWeight (inputCapSobolevData R i L δ) (shiftedInputCapWeight R i δ σ)

theorem shiftedInputCapWeight_contDiffOn (i : Fin (n + 1)) (δ σ : ℝ) :
    ContDiffOn ℝ ∞ (shiftedInputCapWeight R i δ σ) (inputCapDomain d).surface := fun _ hz ↦
  (capWeight_contDiffAt (shiftedRadius_pos R i σ) le_rfl
    (outputHalfPlaneCoordinate_contDiffAt _ hz)).contDiffWithinAt

theorem shiftedInputCapData_valid (i : Fin (n + 1)) {L : ℝ} (hL : 0 ≤ L) (δ σ : ℝ) :
    (shiftedInputCapData R i L δ σ).Valid (inputCapDomain d) :=
  withWeight_valid (inputCapSobolevData_valid R i hL δ) (shiftedInputCapWeight_contDiffOn R i δ σ)
    fun _ _ ↦ Real.exp_pos _

theorem shiftedInputCapWeight_strip (i : Fin (n + 1)) (δ σ : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    shiftedInputCapWeight R i δ σ (R.strip i p) = Real.exp (δ * capProfile 0 (p.1 - σ)) := by
  rw [shiftedInputCapWeight, inputCapCoord_strip R i hp,
    show p.1 = (p.1 - σ) + σ by ring, capWeightExponent_shift _ (R.radius_pos i)]
  ring_nf

/-- **`CylindricalOnEnds` for the shifted input cap end** (`σ ≤ L + 1`). -/
theorem shiftedInputCapData_cylindrical {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
    [IsManifold IM ∞ M] {form : SmoothTwoForm IM M} (K₀ : Perturbation (form := form) (inputCapDomain d))
    (i : Fin (n + 1)) {L σ : ℝ} (hσ : σ ≤ L + 1) (δ : ℝ) :
    CylindricalOnEnds (capPerturbation K₀ (shiftedInputCapEnd R i σ)) (shiftedInputCapData R i L δ σ) δ := by
  intro j p hp
  have hj := fin_one_eq_zero' j
  subst hj
  have hp' : p ∈ interior (endHalfStrip true) := by simpa using hp
  intro e
  have hpi : p.1 < 0 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
    have h := (mem_endInterior_iff (i := (0 : Fin (0 + 1))) (q := p)).1 hp
    simpa using h
  have hpO : p ∈ openStrip := hpi.2
  have hpC : p ∈ closedStrip := Ioo_subset_Icc_self hpO
  set q : ℝ × ℝ := (p.1 + σ, p.2) with hqdef
  have hqC : q ∈ closedStrip := hpC
  have he : e p = R.strip i q := shiftedInputCapEnd_apply R i σ hpC
  have hO : IsOpen (openStrip : Set (ℝ × ℝ)) := isOpen_Ioo.preimage continuous_snd
  have hev : e =ᶠ[𝓝 p] R.strip i ∘ stripShift σ := by
    filter_upwards [hO.mem_nhds hpO] with r hr
    exact shiftedInputCapEnd_apply R i σ (Ioo_subset_Icc_self hr)
  have hD : fderiv ℝ e p = fderiv ℝ (R.strip i) q := by
    rw [hev.fderiv_eq, stripShift_eq_add]
    change fderiv ℝ (fun x ↦ R.strip i (x + ((σ, 0) : ℝ × ℝ))) p = _
    rw [fderiv_comp_add_right]
    congr 1
    ext <;> simp [hqdef]
  obtain ⟨hF, -⟩ := inputCapSobolevData_on_strip R i (L := L) (δ := δ) hqC
  have hF' := hF (by simp only [hqdef]; linarith)
  have h10 : fderiv ℝ e p (1, 0) = R.cylindricalEndVector i (R.strip i q) := by
    rw [hD, strip_fderiv_apply R i hqC, equivRealProdCLM_symm_apply]
    simp
  have h01 : fderiv ℝ e p (0, 1) = I * R.cylindricalEndVector i (R.strip i q) := by
    rw [hD, strip_fderiv_apply R i hqC, equivRealProdCLM_symm_apply]
    simp
  have hpH : p ∈ endHalfStrip (decide ((0 : Fin (0 + 1)) = 0)) := by
    rw [decide_eq_true rfl]
    exact interior_subset hp'
  have hmem : e p ∈ (inputCapDomain d).surface := (shiftedInputCapEnd R i σ).mapsTo_surface hpH
  have hmem' : R.strip i q ∈ (inputCapDomain d).surface := he ▸ hmem
  have hne : R.cylindricalEndVector i (R.strip i q) ≠ 0 := by
    rw [← hF']
    exact inputCapSobolevData_first_ne_zero R i L δ hmem'
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (inputCapSobolevData R i L δ).first (e p) = _
    rw [he, hF', h10]
  · change (inputCapSobolevData R i L δ).second (e p) = _
    rw [inputCapSobolevData_second, he, hF', h01]
  · change (inputCapSobolevData R i L δ).density (e p) * _ = _
    rw [inputCapSobolevData_density_of_mem R i L δ hmem, he, hF', h10,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (normSq_nonneg _)), ← normSq_eq_norm_sq,
      inv_mul_cancel₀ (normSq_pos.mpr hne).ne', ENNReal.ofReal_one]
  · change shiftedInputCapWeight R i δ σ (e p) = _
    rw [he, shiftedInputCapWeight_strip R i δ σ hqC, hqdef]
    simp only [add_sub_cancel_right]
    rw [capProfile_of_nonpos le_rfl hpi.1.le]

/-- **The input weight ratio is bounded** on the open disc (both directions). -/
theorem inputCapWeight_ratio_le (i : Fin (n + 1)) {L δ σ : ℝ} (hL : 0 ≤ L) (hσ : 0 ≤ σ) {z : ℂ}
    (hz : z ∈ openDisc) :
    |shiftedInputCapWeight R i δ σ z / (inputCapSobolevData R i L δ).weight z| ≤
        Real.exp (|δ| * (σ + 2 * L + 2)) ∧
      |(inputCapSobolevData R i L δ).weight z / shiftedInputCapWeight R i δ σ z| ≤
        Real.exp (|δ| * (σ + 2 * L + 2)) := by
  have hzs := DiscBoundaryExpansion.openDisc_subset_surface d hz
  set p := R.chartCoordinate i z
  have hpC : p ∈ closedStrip := R.chartCoordinate_mem_closedStrip i hzs
  have hzp : R.strip i p = z := (R.chart_apply i hpC).symm.trans (R.chart_chartCoordinate i hzs)
  have hw := (inputCapSobolevData_on_strip R i (L := L) (δ := δ) hpC).2
  rw [hzp] at hw
  have hw' := shiftedInputCapWeight_strip R i δ σ hpC
  rw [hzp] at hw'
  rw [hw, hw', ← Real.exp_sub, ← Real.exp_sub, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _), ← mul_sub, ← mul_sub]
  have hb := abs_capProfile_shift_sub_le hL hσ p.1
  refine ⟨exp_mul_le_of_abs_le hb, exp_mul_le_of_abs_le ?_⟩
  rw [abs_sub_comm]
  exact hb

/-! ### The output cap -/

/-- The cylindrical weight of the shifted output cap end. -/
@[expose] def shiftedOutputCapWeight (δ σ : ℝ) (z : ℂ) : ℝ :=
  Real.exp (δ * capWeightExponent 0 ((R.output)⁻¹ * Real.exp (-Real.pi * σ)) 0 (outputCapCoord d hn z))

/-- **The output cap datum with the cylindrical weight of the shifted end.** -/
@[expose] def shiftedOutputCapData (L δ σ : ℝ) : SobolevData :=
  withWeight (outputCapSobolevData R L δ) (shiftedOutputCapWeight R δ σ)

theorem outputInv_pos : 0 < (R.output)⁻¹ := inv_pos.2 (output_pos R)

theorem shiftedOutputCapWeight_contDiffOn (δ σ : ℝ) :
    ContDiffOn ℝ ∞ (shiftedOutputCapWeight R δ σ) (outputCapDomain d hn).surface := fun _ hz ↦
  (capWeight_contDiffAt (mul_pos (outputInv_pos R) (Real.exp_pos _)) le_rfl
    (outputCapCoord_contDiffAt d hn (ne_firstInput_of_mem hz))).contDiffWithinAt

theorem shiftedOutputCapData_valid {L : ℝ} (hL : 0 ≤ L) (δ σ : ℝ) :
    (shiftedOutputCapData R L δ σ).Valid (outputCapDomain d hn) :=
  withWeight_valid (outputCapSobolevData_valid R hL δ) (shiftedOutputCapWeight_contDiffOn R δ σ)
    fun _ _ ↦ Real.exp_pos _

theorem shiftedOutputCapWeight_strip (δ σ : ℝ) {p : ℝ × ℝ} (hp : p ∈ closedStrip) :
    shiftedOutputCapWeight R δ σ (R.strip 0 (-p.1, 1 - p.2)) =
      Real.exp (δ * capProfile 0 (p.1 - σ)) := by
  have hW : outputCapCoord d hn (R.strip 0 (-p.1, 1 - p.2)) =
      ((0 : ℝ) : ℂ) + (((R.output)⁻¹ : ℝ) : ℂ) * stripExp ((p.1 - σ) + σ) p.2 := by
    rw [outputCapCoord_strip R hp, sub_add_cancel]
    push_cast
    ring
  rw [shiftedOutputCapWeight, hW, capWeightExponent_shift _ (outputInv_pos R)]

/-- **`CylindricalOnEnds` for the shifted output cap end** (`σ ≤ L + 1`). -/
theorem shiftedOutputCapData_cylindrical {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {IM : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
    [IsManifold IM ∞ M] {form : SmoothTwoForm IM M}
    (K₀ : Perturbation (form := form) (outputCapDomain d hn)) {L σ : ℝ} (hσ : σ ≤ L + 1) (δ : ℝ) :
    CylindricalOnEnds (capPerturbation K₀ (shiftedOutputCapEnd R σ)) (shiftedOutputCapData R L δ σ) δ := by
  intro j p hp
  have hj := fin_one_eq_zero' j
  subst hj
  have hp' : p ∈ interior (endHalfStrip true) := by simpa using hp
  intro e
  have hpi : p.1 < 0 ∧ p.2 ∈ Ioo (0 : ℝ) 1 := by
    have h := (mem_endInterior_iff (i := (0 : Fin (0 + 1))) (q := p)).1 hp
    simpa using h
  have hpO : p ∈ openStrip := hpi.2
  have hpC : p ∈ closedStrip := Ioo_subset_Icc_self hpO
  set q : ℝ × ℝ := (p.1 + σ, p.2) with hqdef
  have hqC : q ∈ closedStrip := hpC
  set q' : ℝ × ℝ := stripReflect q with hq'def
  have hq'C : q' ∈ closedStrip := stripReflect_mem_closedStrip hqC
  have hq'eq : q' = (-p.1 - σ, 1 - p.2) := by
    simp only [hq'def, hqdef, stripReflect_apply]
    ext
    · simp only [neg_add_rev]
      ring
    · rfl
  have he : e p = R.strip 0 q' := (shiftedOutputCapEnd_apply R σ hpC).trans (by rw [hq'eq])
  have hO : IsOpen (openStrip : Set (ℝ × ℝ)) := isOpen_Ioo.preimage continuous_snd
  have hev : e =ᶠ[𝓝 p] R.strip 0 ∘ stripReflect ∘ stripShift σ := by
    filter_upwards [hO.mem_nhds hpO] with r hr
    change (shiftedOutputCapEnd R σ).toFun r = _
    rw [shiftedOutputCapEnd_apply R σ (Ioo_subset_Icc_self hr)]
    simp only [Function.comp_apply, stripShift_apply, stripReflect_apply]
    congr 1
    ext
    · simp only [neg_add_rev]
      ring
    · rfl
  obtain ⟨hF, -⟩ := outputCapSobolevData_on_strip R (L := L) (δ := δ) hqC
  have hF' := hF (by simp only [hqdef]; linarith)
  have hzq : R.strip 0 (-q.1, 1 - q.2) = R.strip 0 q' := rfl
  have hpH : p ∈ endHalfStrip (decide ((0 : Fin (0 + 1)) = 0)) := by
    rw [decide_eq_true rfl]
    exact interior_subset hp'
  have hmem : e p ∈ (outputCapDomain d hn).surface := (shiftedOutputCapEnd R σ).mapsTo_surface hpH
  have hne : R.cylindricalEndVector 0 (R.strip 0 q') ≠ 0 := by
    intro h0
    apply outputCapSobolevData_first_ne_zero R L δ hmem
    rw [he, ← hzq, hF', hzq, h0, neg_zero]
  have hD10 : fderiv ℝ (R.strip 0) q' (1, 0) = R.cylindricalEndVector 0 (R.strip 0 q') := by
    rw [strip_fderiv_apply R 0 hq'C, equivRealProdCLM_symm_apply]
    simp
  have hdiff : DifferentiableAt ℝ (R.strip 0) q' := by
    by_contra h
    rw [fderiv_zero_of_not_differentiableAt h] at hD10
    exact hne (by simpa using hD10.symm)
  have hD : fderiv ℝ e p = (fderiv ℝ (R.strip 0) q').comp (fderiv ℝ stripReflect q) := by
    rw [hev.fderiv_eq]
    have hcomp : (R.strip 0 ∘ stripReflect) ∘ stripShift σ = R.strip 0 ∘ stripReflect ∘ stripShift σ :=
      rfl
    rw [← hcomp, stripShift_eq_add]
    change fderiv ℝ (fun x ↦ (R.strip 0 ∘ stripReflect) (x + ((σ, 0) : ℝ × ℝ))) p = _
    rw [fderiv_comp_add_right ((σ, 0) : ℝ × ℝ)]
    have hpq : p + ((σ, 0) : ℝ × ℝ) = q := by ext <;> simp [hqdef]
    rw [hpq]
    exact fderiv_comp q hdiff (contDiff_stripReflect.contDiffAt.differentiableAt (by simp))
  have h10 : fderiv ℝ e p (1, 0) = -R.cylindricalEndVector 0 (R.strip 0 q') := by
    rw [hD, ContinuousLinearMap.comp_apply, fderiv_stripReflect, strip_fderiv_apply R 0 hq'C,
      equivRealProdCLM_symm_apply]
    simp
  have h01 : fderiv ℝ e p (0, 1) = I * -R.cylindricalEndVector 0 (R.strip 0 q') := by
    rw [hD, ContinuousLinearMap.comp_apply, fderiv_stripReflect, strip_fderiv_apply R 0 hq'C,
      equivRealProdCLM_symm_apply]
    simp
  refine ⟨?_, ?_, ?_, ?_⟩
  · change (outputCapSobolevData R L δ).first (e p) = _
    rw [he, ← hzq, hF', hzq, h10]
  · change (outputCapSobolevData R L δ).second (e p) = _
    rw [outputCapSobolevData_second, he, ← hzq, hF', hzq, h01]
  · change (outputCapSobolevData R L δ).density (e p) * _ = _
    rw [outputCapSobolevData_density_of_mem R L δ hmem, he, ← hzq, hF', hzq, h10,
      ← ENNReal.ofReal_mul (inv_nonneg.mpr (normSq_nonneg _)), ← normSq_eq_norm_sq,
      inv_mul_cancel₀ (normSq_pos.mpr (neg_ne_zero.2 hne)).ne', ENNReal.ofReal_one]
  · change shiftedOutputCapWeight R δ σ (e p) = _
    rw [he, ← hzq, shiftedOutputCapWeight_strip R δ σ hqC, hqdef]
    simp only [add_sub_cancel_right]
    rw [capProfile_of_nonpos le_rfl hpi.1.le]

/-- **The output weight ratio is bounded** on the open disc (both directions). -/
theorem outputCapWeight_ratio_le {L δ σ : ℝ} (hL : 0 ≤ L) (hσ : 0 ≤ σ) {z : ℂ}
    (hz : z ∈ openDisc) :
    |shiftedOutputCapWeight R δ σ z / (outputCapSobolevData R L δ).weight z| ≤
        Real.exp (|δ| * (σ + 2 * L + 2)) ∧
      |(outputCapSobolevData R L δ).weight z / shiftedOutputCapWeight R δ σ z| ≤
        Real.exp (|δ| * (σ + 2 * L + 2)) := by
  have hzs := DiscBoundaryExpansion.openDisc_subset_surface d hz
  set p₀ := R.chartCoordinate 0 z
  have hp₀C : p₀ ∈ closedStrip := R.chartCoordinate_mem_closedStrip 0 hzs
  set p := stripReflect p₀
  have hpC : p ∈ closedStrip := stripReflect_mem_closedStrip hp₀C
  have hzp : R.strip 0 (-p.1, 1 - p.2) = z := by
    have : ((-p.1, 1 - p.2) : ℝ × ℝ) = p₀ := stripReflect_stripReflect p₀
    rw [this]
    exact (R.chart_apply 0 hp₀C).symm.trans (R.chart_chartCoordinate 0 hzs)
  have hw := (outputCapSobolevData_on_strip R (L := L) (δ := δ) hpC).2
  rw [hzp] at hw
  have hw' := shiftedOutputCapWeight_strip R δ σ hpC
  rw [hzp] at hw'
  rw [hw, hw', ← Real.exp_sub, ← Real.exp_sub, abs_of_pos (Real.exp_pos _),
    abs_of_pos (Real.exp_pos _), ← mul_sub, ← mul_sub]
  have hb := abs_capProfile_shift_sub_le hL hσ p.1
  refine ⟨exp_mul_le_of_abs_le hb, exp_mul_le_of_abs_le ?_⟩
  rw [abs_sub_comm]
  exact hb

end Data

end JainFirst.Unconditional.Polygon.Caps.Excision
