module

public import Mathlib.Analysis.SpecialFunctions.SmoothTransition
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.ContDiff
public import Mathlib.Tactic

@[expose] public section

/-!
# A concrete smooth rounded absolute value

The smoothing is constructed from Mathlib's standard smooth transition.
Its lower bound, exact straight tails, slope bounds and normalized primitive
are conclusions, not assumptions about a chosen bump.
-/

noncomputable section

namespace JainFirst.Pairwise.RoundedAbsoluteValue

set_option backward.isDefEq.respectTransparency false

open Set MeasureTheory
open scoped ContDiff

theorem transition_reflect (t : ℝ) :
    Real.smoothTransition (1 - t) = 1 - Real.smoothTransition t := by
  have hd := ne_of_gt (Real.smoothTransition.pos_denom t)
  unfold Real.smoothTransition
  rw [show 1 - (1 - t) = t by ring, add_comm (expNegInvGlue (1 - t))]
  field_simp
  ring

theorem transition_integral :
    (∫ t in (0 : ℝ)..1, Real.smoothTransition t) = 1 / 2 := by
  have hi := Real.smoothTransition.continuous.intervalIntegrable (μ := volume) (0 : ℝ) 1
  have h := intervalIntegral.integral_comp_sub_left
    (a := (0 : ℝ)) (b := 1) Real.smoothTransition 1
  simp only [sub_self, sub_zero, transition_reflect] at h
  rw [intervalIntegral.integral_sub intervalIntegrable_const hi,
    intervalIntegral.integral_const] at h
  norm_num at h
  linarith

/-- A smooth odd slope, equal to the sign on the two straight tails. -/
def slope (t : ℝ) : ℝ := Real.smoothTransition t - Real.smoothTransition (-t)

theorem slope_odd (t : ℝ) : slope (-t) = -slope t := by
  simp [slope, neg_sub]

@[simp] theorem slope_zero : slope 0 = 0 := by simp [slope]

theorem slope_nonneg {t : ℝ} (ht : 0 ≤ t) : 0 ≤ slope t := by
  rw [slope, Real.smoothTransition.zero_of_nonpos (neg_nonpos.mpr ht), sub_zero]
  exact Real.smoothTransition.nonneg t

theorem slope_eq_one {t : ℝ} (ht : 1 ≤ t) : slope t = 1 := by
  rw [slope, Real.smoothTransition.one_of_one_le ht,
    Real.smoothTransition.zero_of_nonpos (by linarith)]
  norm_num

theorem slope_abs_le_one (t : ℝ) : |slope t| ≤ 1 := by
  rw [abs_le]
  have hp := Real.smoothTransition.nonneg t
  have hn := Real.smoothTransition.nonneg (-t)
  have hpu := Real.smoothTransition.le_one t
  have hnu := Real.smoothTransition.le_one (-t)
  dsimp [slope]
  constructor <;> linarith

theorem slope_abs_lt_one {t : ℝ} (ht : |t| < 1) : |slope t| < 1 := by
  rw [abs_lt] at ht ⊢
  have hp := Real.smoothTransition.nonneg t
  have hn := Real.smoothTransition.nonneg (-t)
  have hpu := Real.smoothTransition.lt_one_of_lt_one ht.2
  have hnu := Real.smoothTransition.lt_one_of_lt_one (show -t < 1 by linarith [ht.1])
  dsimp [slope]
  constructor <;> linarith

theorem contDiff_slope : ContDiff ℝ ∞ slope := by
  exact Real.smoothTransition.contDiff.sub
    (Real.smoothTransition.contDiff.comp contDiff_id.neg)

theorem continuous_slope : Continuous slope := contDiff_slope.continuous

theorem slope_integral : (∫ t in (0 : ℝ)..1, slope t) = 1 / 2 := by
  rw [← transition_integral]
  apply intervalIntegral.integral_congr
  intro t ht
  rw [uIcc_of_le zero_le_one] at ht
  rw [slope, Real.smoothTransition.zero_of_nonpos (neg_nonpos.mpr ht.1), sub_zero]

/-- The normalized rounded absolute value: its minimum is exactly one half. -/
def rounded (t : ℝ) : ℝ := 1 / 2 + ∫ s in (0 : ℝ)..t, slope s

@[simp] theorem rounded_zero : rounded 0 = 1 / 2 := by simp [rounded]

@[simp] theorem rounded_one : rounded 1 = 1 := by
  rw [rounded, slope_integral]
  norm_num

theorem hasDerivAt_rounded (t : ℝ) : HasDerivAt rounded (slope t) t := by
  have hi := intervalIntegral.integral_hasDerivAt_right
    (continuous_slope.intervalIntegrable (μ := volume) 0 t)
    continuous_slope.aestronglyMeasurable.stronglyMeasurableAtFilter
    continuous_slope.continuousAt
  convert hi.const_add (1 / 2 : ℝ) using 1
  rfl

theorem deriv_rounded (t : ℝ) : deriv rounded t = slope t :=
  (hasDerivAt_rounded t).deriv

theorem contDiff_rounded : ContDiff ℝ ∞ rounded := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t => (hasDerivAt_rounded t).differentiableAt, ?_⟩
  simpa only [funext deriv_rounded] using contDiff_slope

theorem rounded_even (t : ℝ) : rounded (-t) = rounded t := by
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t) slope
  simp only [slope_odd, intervalIntegral.integral_neg, neg_zero] at h
  rw [intervalIntegral.integral_symm 0 (-t)] at h
  simp only [rounded]
  linarith

theorem rounded_lower (t : ℝ) : 1 / 2 ≤ rounded t := by
  have hpos (x : ℝ) (hx : 0 ≤ x) : 1 / 2 ≤ rounded x := by
    have h := intervalIntegral.integral_nonneg (μ := volume) hx (fun y hy => slope_nonneg hy.1)
    dsimp [rounded]
    linarith
  rcases le_or_gt 0 t with ht | ht
  · exact hpos t ht
  · rw [← rounded_even]
    exact hpos (-t) (by linarith)

theorem rounded_pos (t : ℝ) : 0 < rounded t := lt_of_lt_of_le (by norm_num) (rounded_lower t)

theorem rounded_eq_self_of_one_le {t : ℝ} (ht : 1 ≤ t) : rounded t = t := by
  have hi := intervalIntegral.integral_add_adjacent_intervals
    (continuous_slope.intervalIntegrable (μ := volume) 0 1) (continuous_slope.intervalIntegrable (μ := volume) 1 t)
  have he : (∫ s in (1 : ℝ)..t, slope s) = t - 1 := by
    calc
      _ = ∫ _s in (1 : ℝ)..t, (1 : ℝ) := by
        apply intervalIntegral.integral_congr
        intro s hs
        rw [uIcc_of_le ht] at hs
        exact slope_eq_one hs.1
      _ = _ := by simp
  rw [slope_integral, he] at hi
  dsimp [rounded]
  linarith

theorem rounded_eq_abs_of_one_le_abs {t : ℝ} (ht : 1 ≤ |t|) : rounded t = |t| := by
  rcases le_or_gt 0 t with h | h
  · rw [abs_of_nonneg h] at ht ⊢
    exact rounded_eq_self_of_one_le ht
  · rw [abs_of_neg h] at ht ⊢
    rw [← rounded_even]
    exact rounded_eq_self_of_one_le ht

theorem abs_le_rounded (t : ℝ) : |t| ≤ rounded t := by
  have hpos (x : ℝ) (hx : 0 ≤ x) : x ≤ rounded x := by
    by_cases h1 : 1 ≤ x
    · exact (rounded_eq_self_of_one_le h1).ge
    have hx1 : x ≤ 1 := (lt_of_not_ge h1).le
    have hi := intervalIntegral.integral_add_adjacent_intervals
      (continuous_slope.intervalIntegrable (μ := volume) 0 x) (continuous_slope.intervalIntegrable (μ := volume) x 1)
    have hbound : (∫ s in x..1, slope s) ≤ 1 - x := by
      have h := intervalIntegral.integral_mono hx1
        (continuous_slope.intervalIntegrable (μ := volume) x 1) intervalIntegrable_const
        (fun s => (abs_le.mp (slope_abs_le_one s)).2)
      simpa using h
    rw [slope_integral] at hi
    dsimp [rounded]
    linarith
  rcases le_or_gt 0 t with ht | ht
  · rw [abs_of_nonneg ht]
    exact hpos t ht
  · rw [abs_of_neg ht, ← rounded_even]
    exact hpos (-t) (by linarith)

theorem deriv_rounded_abs_le_one (t : ℝ) : |deriv rounded t| ≤ 1 := by
  rw [deriv_rounded]
  exact slope_abs_le_one t

theorem deriv_rounded_abs_lt_one {t : ℝ} (ht : |t| < 1) : |deriv rounded t| < 1 := by
  rw [deriv_rounded]
  exact slope_abs_lt_one ht

/-- Its actual primitive, normalized at the origin. -/
def primitive (t : ℝ) : ℝ := ∫ s in (0 : ℝ)..t, rounded s

@[simp] theorem primitive_zero : primitive 0 = 0 := by simp [primitive]

theorem hasDerivAt_primitive (t : ℝ) : HasDerivAt primitive (rounded t) t :=
  intervalIntegral.integral_hasDerivAt_right
    (contDiff_rounded.continuous.intervalIntegrable (μ := volume) 0 t)
    contDiff_rounded.continuous.aestronglyMeasurable.stronglyMeasurableAtFilter
    contDiff_rounded.continuous.continuousAt

theorem contDiff_primitive : ContDiff ℝ ∞ primitive := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun t => (hasDerivAt_primitive t).differentiableAt, ?_⟩
  have he : deriv primitive = rounded := funext (fun t => (hasDerivAt_primitive t).deriv)
  rw [he]
  exact contDiff_rounded

theorem primitive_odd (t : ℝ) : primitive (-t) = -primitive t := by
  have h := intervalIntegral.integral_comp_neg (a := (0 : ℝ)) (b := t) rounded
  simp only [rounded_even, neg_zero] at h
  rw [intervalIntegral.integral_symm 0 (-t)] at h
  exact (neg_eq_iff_eq_neg.mpr h).symm

/-- Radius-R rounding. For R>0 its uniform lower bound is R/2. -/
def scaled (R t : ℝ) : ℝ := R * rounded (t / R)

def scaledPrimitive (R t : ℝ) : ℝ := R ^ 2 * primitive (t / R)

theorem contDiff_scaled (R : ℝ) : ContDiff ℝ ∞ (scaled R) :=
  contDiff_const.mul (contDiff_rounded.comp (contDiff_id.div_const R))

theorem scaled_even (R t : ℝ) : scaled R (-t) = scaled R t := by
  simp [scaled, neg_div, rounded_even]

theorem scaled_lower {R : ℝ} (hR : 0 < R) (t : ℝ) : R / 2 ≤ scaled R t := by
  have h := mul_le_mul_of_nonneg_left (rounded_lower (t / R)) hR.le
  simpa only [scaled, div_eq_mul_inv, one_mul] using h

theorem scaled_pos {R : ℝ} (hR : 0 < R) (t : ℝ) : 0 < scaled R t :=
  lt_of_lt_of_le (by positivity) (scaled_lower hR t)

theorem radius_mul_abs_div {R : ℝ} (hR : 0 < R) (t : ℝ) : R * |t / R| = |t| := by
  rw [abs_div, abs_of_pos hR]
  field_simp

theorem abs_le_scaled {R : ℝ} (hR : 0 < R) (t : ℝ) : |t| ≤ scaled R t := by
  calc
    |t| = R * |t / R| := (radius_mul_abs_div hR t).symm
    _ ≤ R * rounded (t / R) := mul_le_mul_of_nonneg_left (abs_le_rounded _) hR.le
    _ = _ := rfl

theorem scaled_eq_abs_of_radius_le {R t : ℝ} (hR : 0 < R) (ht : R ≤ |t|) :
    scaled R t = |t| := by
  have h : 1 ≤ |t / R| := by
    rw [abs_div, abs_of_pos hR, le_div_iff₀ hR]
    simpa using ht
  rw [scaled, rounded_eq_abs_of_one_le_abs h]
  exact radius_mul_abs_div hR t

theorem hasDerivAt_scaled {R : ℝ} (hR : 0 < R) (t : ℝ) :
    HasDerivAt (scaled R) (slope (t / R)) t := by
  have h := ((hasDerivAt_rounded (t / R)).comp t ((hasDerivAt_id t).div_const R)).const_mul R
  convert h using 1
  · funext x; rfl
  · field_simp

theorem deriv_scaled {R : ℝ} (hR : 0 < R) (t : ℝ) :
    deriv (scaled R) t = slope (t / R) := (hasDerivAt_scaled hR t).deriv

theorem deriv_scaled_abs_le_one {R : ℝ} (hR : 0 < R) (t : ℝ) :
    |deriv (scaled R) t| ≤ 1 := by
  rw [deriv_scaled hR]
  exact slope_abs_le_one _

theorem deriv_scaled_abs_lt_one {R t : ℝ} (hR : 0 < R) (ht : |t| < R) :
    |deriv (scaled R) t| < 1 := by
  rw [deriv_scaled hR]
  apply slope_abs_lt_one
  rw [abs_div, abs_of_pos hR, div_lt_iff₀ hR]
  simpa using ht

@[simp] theorem scaledPrimitive_zero (R : ℝ) : scaledPrimitive R 0 = 0 := by
  simp [scaledPrimitive]

theorem scaledPrimitive_odd (R t : ℝ) : scaledPrimitive R (-t) = -scaledPrimitive R t := by
  simp [scaledPrimitive, neg_div, primitive_odd]

theorem hasDerivAt_scaledPrimitive {R : ℝ} (hR : 0 < R) (t : ℝ) :
    HasDerivAt (scaledPrimitive R) (scaled R t) t := by
  have h := ((hasDerivAt_primitive (t / R)).comp t ((hasDerivAt_id t).div_const R)).const_mul (R ^ 2)
  convert h using 1
  · funext x; rfl
  · dsimp [scaled]
    field_simp

theorem contDiff_scaledPrimitive (R : ℝ) : ContDiff ℝ ∞ (scaledPrimitive R) :=
  contDiff_const.mul (contDiff_primitive.comp (contDiff_id.div_const R))

end JainFirst.Pairwise.RoundedAbsoluteValue
