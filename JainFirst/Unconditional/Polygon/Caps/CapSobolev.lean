module

public import JainFirst.NativeInterface.Sobolev
public import JainFirst.Floer.Cards.ClassInvariantAsymptotics
import all JainFirst.Floer.Cards.ClassInvariantAsymptotics
public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Analysis.SpecialFunctions.Log.Deriv

/-!
# Weighted Sobolev data of a cap (Seidel (8.15)–(8.18) on the half-plane `H`)

Seidel, *Fukaya categories and Picard–Lefschetz theory*, §8h–i: the weighted Sobolev spaces of a
surface with strip-like ends use a cylindrical metric on the ends and the weight `e^{δ|s|}`; here
this is applied to a cap (one boundary puncture, §11g, (11.39)). The cap is described by a
half-plane coordinate `Wc` in which the cap end is the centred strip `c + r · stripExp (s, t)`,
`s ≤ 0` (exterior of the half-disc of radius `r`), and the filled-in point is `Wc = c`;
`dz` is the factor with `∂ₛ (chart) = dz · (Wc - c)`.

* `capCollar c κ`: `0` on `|w - c| ≤ κ`, `1` on `|w - c| ≥ 2κ`.
* `capDisplacement c κ w = I + capCollar (w - c - I)`: nonvanishing on the closed upper half-plane.
* `capDepth c r w = -log (|w - c|² / r²) / (2π)`: equals `s` on the centred strip.
* `capProfile L s`: smooth, `= |s|` for `s ≤ 0` and for `1 ≤ s ≤ L`, `= L` for `s ≥ L + 1`.
* `capSobolevData Wc dz c r L δ`: `first = dz · capDisplacement (Wc)` with `κ = r e^{-π(L+1)} / 2`,
  `second = I · first`, `density = |first|⁻²`, `weight = exp (δ · capProfile L (capDepth (Wc)))`
  (and `exp (δ L)` at the filled point).

Main results: `capSobolevData_valid` (`SobolevData.Valid` on any set on which `Wc, dz` are smooth,
`Wc` has nonnegative imaginary part and `dz ≠ 0`; the filled point is an ORDINARY point), and
`capSobolevData_on_strip`: on the centred strip with `s ≤ L + 1` the frame is `dz · (Wc - c)`
(the chart frame), and the weight is `e^{δ|s|}` for `s ≤ 0` and `e^{δ s}` for `1 ≤ s ≤ L`
(cylindrical normalization on the cap end, agreement with the polygon on the neck).
-/

public noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped ContDiff ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace JainFirst.Unconditional.Polygon.Caps

open JainFirst.Floer JainFirst.NativeInterface

/-- The cap collar cutoff: `0` near the filled point, `1` off the disc of radius `2κ`. -/
@[expose] def capCollar (c κ : ℝ) (w : ℂ) : ℝ :=
  Real.smoothTransition ((normSq (w - c) - κ ^ 2) / (3 * κ ^ 2))

theorem capCollar_nonneg (c κ : ℝ) (w : ℂ) : 0 ≤ capCollar c κ w :=
  Real.smoothTransition.nonneg _

theorem capCollar_le_one (c κ : ℝ) (w : ℂ) : capCollar c κ w ≤ 1 :=
  Real.smoothTransition.le_one _

theorem contDiff_normSq_sub (c : ℂ) : ContDiff ℝ ∞ (fun w : ℂ ↦ normSq (w - c)) := by
  have h : (fun w : ℂ ↦ normSq (w - c)) =
      fun w ↦ reCLM (w - c) * reCLM (w - c) + imCLM (w - c) * imCLM (w - c) := by
    funext w
    simp only [normSq_apply, reCLM_apply, imCLM_apply]
  rw [h]
  have hs : ContDiff ℝ ∞ (fun w : ℂ ↦ w - c) := contDiff_id.sub contDiff_const
  exact ((reCLM.contDiff.comp hs).mul (reCLM.contDiff.comp hs)).add
    ((imCLM.contDiff.comp hs).mul (imCLM.contDiff.comp hs))

theorem capCollar_contDiff (c κ : ℝ) : ContDiff ℝ ∞ (capCollar c κ) :=
  Real.smoothTransition.contDiff.comp (((contDiff_normSq_sub _).sub contDiff_const).div_const _)

theorem capCollar_eq_one {c κ : ℝ} (hκ : 0 < κ) {w : ℂ} (h : 4 * κ ^ 2 ≤ normSq (w - c)) :
    capCollar c κ w = 1 := by
  apply Real.smoothTransition.one_of_one_le
  rw [le_div_iff₀ (by positivity)]
  linarith

/-- The interpolated displacement of the cap frame. -/
@[expose] def capDisplacement (c κ : ℝ) (w : ℂ) : ℂ :=
  I + (capCollar c κ w : ℂ) * (w - c - I)

theorem capDisplacement_contDiff (c κ : ℝ) : ContDiff ℝ ∞ (capDisplacement c κ) :=
  contDiff_const.add ((ofRealCLM.contDiff.comp (capCollar_contDiff c κ)).mul
    ((contDiff_id.sub contDiff_const).sub contDiff_const))

theorem capDisplacement_eq {c κ : ℝ} (hκ : 0 < κ) {w : ℂ} (h : 4 * κ ^ 2 ≤ normSq (w - c)) :
    capDisplacement c κ w = w - c := by
  rw [capDisplacement, capCollar_eq_one hκ h, ofReal_one, one_mul]
  ring

theorem capDisplacement_ne_zero {c κ : ℝ} (hκ : 0 < κ) {w : ℂ} (hw : 0 ≤ w.im) :
    capDisplacement c κ w ≠ 0 := by
  set a := capCollar c κ w with ha
  by_cases h1 : a = 1
  · intro he
    have hz : w - c = 0 := by
      have := he
      rw [capDisplacement, ← ha, h1, ofReal_one, one_mul] at this
      linear_combination this
    have hn : normSq (w - c) = 0 := by rw [hz, map_zero]
    have hlt : normSq (w - c) < 4 * κ ^ 2 := by rw [hn]; positivity
    have h0 : capCollar c κ w = 0 := by
      apply Real.smoothTransition.zero_of_nonpos
      apply div_nonpos_of_nonpos_of_nonneg _ (by positivity)
      rw [hn]
      nlinarith
    rw [← ha, h1] at h0
    exact one_ne_zero h0
  · have hlt : a < 1 := lt_of_le_of_ne (capCollar_le_one c κ w) h1
    have h0 : 0 ≤ a := capCollar_nonneg c κ w
    have him : 0 < (capDisplacement c κ w).im := by
      simp only [capDisplacement, ← ha, add_im, I_im, mul_im, ofReal_re, ofReal_im, sub_im,
        zero_mul, add_zero, sub_zero]
      nlinarith
    intro he
    rw [he, zero_im] at him
    exact lt_irrefl 0 him

theorem norm_stripExp' (s t : ℝ) : ‖stripExp s t‖ = Real.exp (-Real.pi * s) := by
  simp [stripExp, stripPoint, Complex.norm_exp]

/-- The longitudinal coordinate of the centred strip, read from the half-plane coordinate. -/
@[expose] def capDepth (c r : ℝ) (w : ℂ) : ℝ :=
  -Real.log (normSq (w - c) / r ^ 2) / (2 * Real.pi)

theorem capDepth_strip (c : ℝ) {r : ℝ} (hr : 0 < r) (s t : ℝ) :
    capDepth c r ((c : ℂ) + (r : ℂ) * stripExp s t) = s := by
  have hn : normSq ((c : ℂ) + (r : ℂ) * stripExp s t - c) =
      r ^ 2 * Real.exp (-Real.pi * s) ^ 2 := by
    rw [add_sub_cancel_left, normSq_eq_norm_sq, norm_mul, norm_real, Real.norm_eq_abs,
      abs_of_pos hr, norm_stripExp', mul_pow]
  rw [capDepth, hn, mul_div_cancel_left₀ _ (pow_ne_zero _ hr.ne'), ← Real.exp_nat_mul,
    Real.log_exp]
  field_simp
  push_cast
  ring

/-- Smooth profile: `|s|` on `s ≤ 0` and on `[1, L]`, the constant `L` beyond `L + 1`. -/
@[expose] def capProfile (L s : ℝ) : ℝ :=
  (-s + 2 * s * Real.smoothTransition s) * (1 - Real.smoothTransition (s - L)) +
    L * Real.smoothTransition (s - L)

theorem capProfile_contDiff (L : ℝ) : ContDiff ℝ ∞ (capProfile L) := by
  have hσ : ContDiff ℝ ∞ Real.smoothTransition := Real.smoothTransition.contDiff
  have hσL : ContDiff ℝ ∞ (fun s : ℝ ↦ Real.smoothTransition (s - L)) :=
    hσ.comp (contDiff_id.sub contDiff_const)
  exact ((contDiff_id.neg.add ((contDiff_const.mul contDiff_id).mul hσ)).mul
    (contDiff_const.sub hσL)).add (contDiff_const.mul hσL)

theorem capProfile_of_nonpos {L : ℝ} (hL : 0 ≤ L) {s : ℝ} (hs : s ≤ 0) : capProfile L s = |s| := by
  rw [capProfile, Real.smoothTransition.zero_of_nonpos hs,
    Real.smoothTransition.zero_of_nonpos (by linarith), abs_of_nonpos hs]
  ring

theorem capProfile_of_mem {L s : ℝ} (h1 : 1 ≤ s) (hL : s ≤ L) : capProfile L s = s := by
  rw [capProfile, Real.smoothTransition.one_of_one_le h1,
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  ring

theorem capProfile_of_ge {L s : ℝ} (hL : 0 ≤ L) (h : L + 1 ≤ s) : capProfile L s = L := by
  rw [capProfile, Real.smoothTransition.one_of_one_le (show 1 ≤ s - L by linarith),
    Real.smoothTransition.one_of_one_le (show 1 ≤ s by linarith)]
  ring

/-- The exponent of the cap weight: the profile of the depth, and `L` at the filled point. -/
@[expose] def capWeightExponent (c r L : ℝ) (w : ℂ) : ℝ :=
  if w = c then L else capProfile L (capDepth c r w)

/-- The collar radius used by the cap frame. -/
@[expose] def capRadius (r L : ℝ) : ℝ := r * Real.exp (-Real.pi * (L + 1)) / 2

theorem capRadius_pos {r : ℝ} (hr : 0 < r) (L : ℝ) : 0 < capRadius r L := by
  unfold capRadius
  positivity

/-- **The cap Sobolev datum.** -/
@[expose] def capSobolevData (Wc dz : ℂ → ℂ) (c r L δ : ℝ) (Sf : Set ℂ) : SobolevData where
  first z := dz z * capDisplacement c (capRadius r L) (Wc z)
  second z := I * (dz z * capDisplacement c (capRadius r L) (Wc z))
  density z := by
    classical
    exact Sf.piecewise
      (fun z ↦ ENNReal.ofReal ((normSq (dz z * capDisplacement c (capRadius r L) (Wc z)))⁻¹))
      (fun _ ↦ 1) z
  weight z := Real.exp (δ * capWeightExponent c r L (Wc z))

section Valid

variable {Wc dz : ℂ → ℂ} {c r L δ : ℝ} {Sf : Set ℂ}

theorem capSobolevData_first (z : ℂ) :
    (capSobolevData Wc dz c r L δ Sf).first z = dz z * capDisplacement c (capRadius r L) (Wc z) :=
  rfl

theorem capSobolevData_second (z : ℂ) :
    (capSobolevData Wc dz c r L δ Sf).second z = I * (capSobolevData Wc dz c r L δ Sf).first z :=
  rfl

theorem capSobolevData_weight (z : ℂ) :
    (capSobolevData Wc dz c r L δ Sf).weight z = Real.exp (δ * capWeightExponent c r L (Wc z)) :=
  rfl

theorem capSobolevData_density_of_mem {z : ℂ} (hz : z ∈ Sf) :
    (capSobolevData Wc dz c r L δ Sf).density z =
      ENNReal.ofReal ((normSq ((capSobolevData Wc dz c r L δ Sf).first z))⁻¹) := by
  classical
  simp only [capSobolevData]
  exact Set.piecewise_eq_of_mem _ _ _ hz

/-- Near a point of the cap coordinate other than the filled point, the weight exponent is the
profile of the depth. -/
theorem capWeightExponent_eventuallyEq {x : ℂ} (hW : ContinuousAt Wc x) (hx : Wc x ≠ c) :
    (fun z ↦ capWeightExponent c r L (Wc z)) =ᶠ[𝓝 x]
      fun z ↦ capProfile L (capDepth c r (Wc z)) := by
  filter_upwards [hW.eventually_ne hx] with z hz
  simp [capWeightExponent, hz]

/-- Near the filled point the weight exponent is the constant `L`. -/
theorem capWeightExponent_eventually_const (hr : 0 < r) (hL : 0 ≤ L) {x : ℂ}
    (hW : ContinuousAt Wc x) (hx : Wc x = c) :
    (fun z ↦ capWeightExponent c r L (Wc z)) =ᶠ[𝓝 x] fun _ ↦ L := by
  set ε := r ^ 2 * Real.exp (-2 * Real.pi * (L + 1)) with hε
  have hεpos : 0 < ε := by positivity
  have hc : ContinuousAt (fun z ↦ normSq (Wc z - c)) x :=
    ((contDiff_normSq_sub (c : ℂ)).continuous.continuousAt).comp hW
  have h0 : normSq (Wc x - c) = 0 := by rw [hx, sub_self, map_zero]
  have hev : ∀ᶠ z in 𝓝 x, normSq (Wc z - c) < ε := by
    have := hc.eventually (gt_mem_nhds (show normSq (Wc x - c) < ε by rw [h0]; exact hεpos))
    exact this
  filter_upwards [hev] with z hz
  by_cases hzc : Wc z = c
  · simp [capWeightExponent, hzc]
  · simp only [capWeightExponent, hzc]
    apply capProfile_of_ge hL
    have hpos : 0 < normSq (Wc z - c) := normSq_pos.mpr (sub_ne_zero.mpr hzc)
    have hlog : Real.log (normSq (Wc z - c) / r ^ 2) ≤ -2 * Real.pi * (L + 1) := by
      rw [← Real.log_exp (-2 * Real.pi * (L + 1))]
      apply Real.log_le_log (div_pos hpos (by positivity))
      rw [div_le_iff₀ (by positivity)]
      rw [hε] at hz
      linarith
    rw [capDepth, le_div_iff₀ (by positivity)]
    nlinarith [Real.pi_pos]

theorem capWeight_contDiffAt (hr : 0 < r) (hL : 0 ≤ L) {x : ℂ} (hW : ContDiffAt ℝ ∞ Wc x) :
    ContDiffAt ℝ ∞ (fun z ↦ Real.exp (δ * capWeightExponent c r L (Wc z))) x := by
  by_cases hx : Wc x = c
  · have he := capWeightExponent_eventually_const (L := L) hr hL hW.continuousAt hx
    exact (contDiffAt_const (c := Real.exp (δ * L))).congr_of_eventuallyEq
      (he.mono fun z hz ↦ by simp only [hz])
  · have he := capWeightExponent_eventuallyEq (r := r) (L := L) hW.continuousAt hx
    have hpos : 0 < normSq (Wc x - c) := normSq_pos.mpr (sub_ne_zero.mpr hx)
    have hn : ContDiffAt ℝ ∞ (fun z ↦ normSq (Wc z - c) / r ^ 2) x :=
      ((contDiff_normSq_sub (c : ℂ)).contDiffAt.comp x hW).div_const _
    have hlog : ContDiffAt ℝ ∞ (fun z ↦ capDepth c r (Wc z)) x :=
      ((hn.log (div_pos hpos (by positivity)).ne').neg).div_const _
    have hfull : ContDiffAt ℝ ∞
        (fun z ↦ Real.exp (δ * capProfile L (capDepth c r (Wc z)))) x :=
      ((contDiffAt_const (c := δ)).mul ((capProfile_contDiff L).contDiffAt.comp x hlog)).exp
    exact hfull.congr_of_eventuallyEq (he.mono fun z hz ↦ by simp only [hz])

theorem capFirst_ne_zero (hr : 0 < r) {z : ℂ} (hdz : dz z ≠ 0) (him : 0 ≤ (Wc z).im) :
    dz z * capDisplacement c (capRadius r L) (Wc z) ≠ 0 :=
  mul_ne_zero hdz (capDisplacement_ne_zero (capRadius_pos hr L) him)

/-- **Validity of the cap Sobolev datum** on any set `Sf` (in applications the cap surface, which
contains the filled point as an ordinary point). -/
theorem capSobolevData_valid {n : ℕ} (d : Domain n) (hr : 0 < r) (hL : 0 ≤ L)
    (hW : ∀ z ∈ d.surface, ContDiffAt ℝ ∞ Wc z) (hdz : ∀ z ∈ d.surface, ContDiffAt ℝ ∞ dz z)
    (him : ∀ z ∈ d.surface, 0 ≤ (Wc z).im) (hne : ∀ z ∈ d.surface, dz z ≠ 0) :
    (capSobolevData Wc dz c r L δ d.surface).Valid d := by
  have hF : ∀ z ∈ d.surface, ContDiffAt ℝ ∞
      (fun z ↦ dz z * capDisplacement c (capRadius r L) (Wc z)) z := fun z hz ↦
    (hdz z hz).mul ((capDisplacement_contDiff c _).contDiffAt.comp z (hW z hz))
  have hMeas : MeasurableSet d.surface :=
    isClosed_closedBall.measurableSet.diff (finite_range d.puncture).measurableSet
  have hInv : ContDiffOn ℝ ∞
      (fun z ↦ (normSq (dz z * capDisplacement c (capRadius r L) (Wc z)))⁻¹) d.surface := by
    intro z hz
    have h := (contDiff_normSq_sub (0 : ℂ)).contDiffAt.comp z (hF z hz)
    simp only [Function.comp_def, sub_zero] at h
    exact (h.inv (normSq_pos.mpr (capFirst_ne_zero hr (hne z hz) (him z hz))).ne').contDiffWithinAt
  refine ⟨fun z hz ↦ (hF z hz).contDiffWithinAt,
    fun z hz ↦ (contDiffAt_const.mul (hF z hz)).contDiffWithinAt,
    fun z hz ↦ (capWeight_contDiffAt hr hL (hW z hz)).contDiffWithinAt, ?_, ?_, ?_⟩
  · refine hInv.congr fun z hz ↦ ?_
    rw [capSobolevData_density_of_mem hz, ENNReal.toReal_ofReal (inv_nonneg.mpr (normSq_nonneg _))]
    rfl
  · classical
    have hCont : ContinuousOn (fun z ↦ ENNReal.ofReal
        ((normSq (dz z * capDisplacement c (capRadius r L) (Wc z)))⁻¹)) d.surface :=
      ENNReal.continuous_ofReal.comp_continuousOn hInv.continuousOn
    exact hCont.measurable_piecewise continuous_const.continuousOn hMeas
  · intro z hz
    have hfz := capFirst_ne_zero (c := c) (L := L) hr (hne z hz) (him z hz)
    refine ⟨Real.exp_pos _, ?_, ?_, ?_⟩
    · rw [capSobolevData_density_of_mem hz]
      exact ENNReal.ofReal_pos.mpr (inv_pos.mpr (normSq_pos.mpr hfz))
    · rw [capSobolevData_density_of_mem hz]
      exact ENNReal.ofReal_lt_top
    · let a := dz z * capDisplacement c (capRadius r L) (Wc z)
      have hEq : (fun v : ℝ × ℝ ↦ v.1 • a + v.2 • (I * a)) =
          (fun w : ℂ ↦ w * a) ∘ equivRealProdCLM.symm := by
        funext v
        rw [Function.comp_apply, equivRealProdCLM_symm_apply, Complex.real_smul, Complex.real_smul]
        ring
      change Bijective (fun v : ℝ × ℝ ↦ v.1 • a + v.2 • (I * a))
      rw [hEq]
      exact (Equiv.mulRight₀ a hfz).bijective.comp equivRealProdCLM.symm.bijective

/-- **The cap datum on the centred strip.** At a point whose cap coordinate is
`c + r · stripExp (s, t)` with `s ≤ L + 1`, the frame is the chart frame `dz · (Wc - c)`, and the weight is
`exp (δ · capProfile L s)` (hence `e^{δ|s|}` for `s ≤ 0`, `e^{δ s}` for `1 ≤ s ≤ L`). -/
theorem capSobolevData_on_strip (hr : 0 < r) {z : ℂ} {s t : ℝ}
    (hz : Wc z = (c : ℂ) + (r : ℂ) * stripExp s t) :
    (s ≤ L + 1 → (capSobolevData Wc dz c r L δ Sf).first z = dz z * (Wc z - c)) ∧
      (capSobolevData Wc dz c r L δ Sf).weight z = Real.exp (δ * capProfile L s) := by
  have hne : Wc z ≠ c := by
    rw [hz]
    intro h
    have h0 : (r : ℂ) * stripExp s t = 0 := by linear_combination h
    exact mul_ne_zero (ofReal_ne_zero.mpr hr.ne') (neg_ne_zero.mpr (Complex.exp_ne_zero _)) h0
  refine ⟨fun hs ↦ ?_, ?_⟩
  · rw [capSobolevData_first, capDisplacement_eq (capRadius_pos hr L)]
    have hn : normSq (Wc z - c) = r ^ 2 * Real.exp (-Real.pi * s) ^ 2 := by
      rw [hz, add_sub_cancel_left, normSq_eq_norm_sq, norm_mul, norm_real, Real.norm_eq_abs,
        abs_of_pos hr, norm_stripExp', mul_pow]
    rw [hn, capRadius, div_pow, mul_pow]
    have he : Real.exp (-Real.pi * (L + 1)) ≤ Real.exp (-Real.pi * s) :=
      Real.exp_le_exp.mpr (by nlinarith [Real.pi_pos])
    have he2 := pow_le_pow_left₀ (Real.exp_pos _).le he 2
    nlinarith [sq_nonneg r]
  · simp only [capSobolevData_weight, capWeightExponent, hne]
    rw [hz, capDepth_strip c hr, ite_false]

end Valid

end JainFirst.Unconditional.Polygon.Caps
