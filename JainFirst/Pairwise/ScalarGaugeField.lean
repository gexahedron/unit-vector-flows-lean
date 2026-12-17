module

public import JainFirst.Pairwise.BalancedHamiltonian
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.LpSeminorm.Basic
public import Mathlib.Analysis.Calculus.FDeriv.CompCLM
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Normed.Operator.Prod

@[expose] public section

/-!
# The actual integral-defined scalar gauge and its ordinary first jets

These are real calculus and essential-boundedness statements for the explicit
multiplier used in revision 12. The primitive is the actual interval integral.
No derivative or primitive-growth identity is an input assumption.

The completed native StripFibreMap specialization is a separate attachment.
-/

noncomputable section

open Set Filter MeasureTheory
open scoped ContDiff ENNReal Topology

namespace JainFirst.Simplification13

open JainFirst.Simplification12

set_option maxHeartbeats 600000
set_option backward.isDefEq.respectTransparency false

def crossingPrimitive (q : ℝ → ℝ) (s : ℝ) : ℝ := ∫ r in 0..s, q r

theorem crossingPrimitive_hasDerivAt {q : ℝ → ℝ} (hq : Continuous q) (s : ℝ) :
    HasDerivAt (crossingPrimitive q) (q s) s :=
  intervalIntegral.integral_hasDerivAt_right (hq.intervalIntegrable _ _)
    hq.aestronglyMeasurable.stronglyMeasurableAtFilter hq.continuousAt

theorem crossingPrimitive_contDiff {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (crossingPrimitive q) := by
  apply contDiff_infty_iff_deriv.mpr
  refine ⟨fun s ↦ (crossingPrimitive_hasDerivAt hq.continuous s).differentiableAt, ?_⟩
  have hd : deriv (crossingPrimitive q) = q :=
    funext fun s ↦ (crossingPrimitive_hasDerivAt hq.continuous s).deriv
  rw [hd]
  exact hq

theorem crossingPrimitive_abs_le {q : ℝ → ℝ} {a : ℝ}
    (hb : ∀ s, |q s| ≤ a) (s : ℝ) : |crossingPrimitive q s| ≤ a * |s| := by
  have h := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := s) (f := q) (C := a) (fun r _ ↦ by simpa using hb r)
  simpa [crossingPrimitive, Real.norm_eq_abs] using h

theorem crossingPrimitive_right {q : ℝ → ℝ} {a s : ℝ} (hq : Continuous q)
    (ht : ∀ r ≥ 1, q r = a) (hs : 1 ≤ s) :
    crossingPrimitive q s = crossingPrimitive q 1 + (s - 1) * a := by
  rw [crossingPrimitive, crossingPrimitive,
    ← intervalIntegral.integral_add_adjacent_intervals (hq.intervalIntegrable 0 1)
      (hq.intervalIntegrable 1 s)]
  congr 1
  rw [show (∫ r in (1 : ℝ)..s, q r) = (∫ _ in (1 : ℝ)..s, a) by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_le hs]
    exact fun r hr ↦ ht r hr.1]
  simp only [intervalIntegral.integral_const, smul_eq_mul]

theorem crossingPrimitive_left {q : ℝ → ℝ} {a s : ℝ} (hq : Continuous q)
    (ht : ∀ r ≤ -1, q r = -a) (hs : s ≤ -1) :
    crossingPrimitive q s = crossingPrimitive q (-1) + (s + 1) * (-a) := by
  rw [crossingPrimitive, crossingPrimitive,
    ← intervalIntegral.integral_add_adjacent_intervals (hq.intervalIntegrable 0 (-1))
      (hq.intervalIntegrable (-1) s)]
  congr 1
  rw [show (∫ r in (-1 : ℝ)..s, q r) = (∫ _ in (-1 : ℝ)..s, -a) by
    apply intervalIntegral.integral_congr
    rw [uIcc_of_ge hs]
    exact fun r hr ↦ ht r hr.2]
  simp only [intervalIntegral.integral_const, smul_eq_mul, sub_neg_eq_add]

/-- Uniform primitive growth follows from the actual bounded crossing and its
two constant tails; it is not assumed as extra asymptotic data. -/
theorem crossingPrimitive_growth {q : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : Continuous q) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a) (s : ℝ) :
    -2 * a ≤ crossingPrimitive q s - a * |s| ∧
      crossingPrimitive q s - a * |s| ≤ 0 := by
  have h := (abs_le.mp (crossingPrimitive_abs_le hb s))
  refine ⟨?_, by linarith⟩
  by_cases hs : 1 ≤ s
  · rw [crossingPrimitive_right hq hr hs, abs_of_nonneg (by linarith : 0 ≤ s)]
    have h1 := (abs_le.mp (crossingPrimitive_abs_le hb 1)).1
    norm_num at h1
    nlinarith
  · by_cases hs' : s ≤ -1
    · rw [crossingPrimitive_left hq hl hs', abs_of_nonpos (by linarith : s ≤ 0)]
      have h1 := (abs_le.mp (crossingPrimitive_abs_le hb (-1))).1
      norm_num at h1
      nlinarith
    · have hsmall : |s| ≤ 1 := abs_le.mpr ⟨by linarith, by linarith⟩
      have hmul := mul_le_mul_of_nonneg_left hsmall ha
      linarith

def crossingGauge (a : ℝ) (q : ℝ → ℝ) : ℝ → ℝ :=
  scalarGauge a (crossingPrimitive q)

theorem crossingGauge_pos (a : ℝ) (q : ℝ → ℝ) (s : ℝ) :
    0 < crossingGauge a q s := scalarGauge_pos a (crossingPrimitive q) s

theorem crossingGauge_bounds {q : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : Continuous q) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a) (s : ℝ) :
    Real.exp (-2 * a) ≤ crossingGauge a q s ∧ crossingGauge a q s ≤ 2 := by
  obtain ⟨hlo, hup⟩ := crossingPrimitive_growth ha hq hb hl hr s
  have habs : |a * s| = a * |s| := by rw [abs_mul, abs_of_nonneg ha]
  simpa only [crossingGauge, neg_mul] using
    (scalarGauge_bounds (ε := a) (s := s) (Q := crossingPrimitive q) (C := 2 * a)
      (by simpa [habs] using hlo) (by simpa [habs] using hup))

theorem crossingGauge_hasDerivAt {q : ℝ → ℝ} (hq : Continuous q) (a s : ℝ) :
    HasDerivAt (crossingGauge a q)
      (crossingGauge a q s * (q s - a * Real.tanh (a * s))) s :=
  scalarGauge_hasDerivAt (crossingPrimitive_hasDerivAt hq s)

theorem crossingGauge_contDiff {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (a : ℝ) :
    ContDiff ℝ ∞ (crossingGauge a q) := by
  exact (crossingPrimitive_contDiff hq).exp.div
    ((contDiff_const.mul contDiff_id).cosh) (fun s ↦ (Real.cosh_pos (a * s)).ne')

theorem crossingGauge_inv_contDiff {q : ℝ → ℝ} (hq : ContDiff ℝ ∞ q) (a : ℝ) :
    ContDiff ℝ ∞ (fun s ↦ (crossingGauge a q s)⁻¹) :=
  (crossingGauge_contDiff hq a).inv (fun s ↦ (crossingGauge_pos a q s).ne')

theorem crossingGauge_inv_hasDerivAt {q : ℝ → ℝ} (hq : Continuous q) (a s : ℝ) :
    HasDerivAt (fun r ↦ (crossingGauge a q r)⁻¹)
      ((crossingGauge a q s)⁻¹ * (a * Real.tanh (a * s) - q s)) s := by
  convert (crossingGauge_hasDerivAt hq a s).inv (crossingGauge_pos a q s).ne' using 1
  field_simp
  ring

theorem crossingGauge_deriv_bound {q : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : Continuous q) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a) (s : ℝ) :
    |deriv (crossingGauge a q) s| ≤ 4 * a := by
  have hg := crossingGauge_pos a q s
  have hc : |a * Real.tanh (a * s)| ≤ a := by
    rw [abs_mul, abs_of_nonneg ha]
    nlinarith [Real.abs_tanh_lt_one (a * s)]
  have hd := scalar_gauge_derivative_bound
    (g := crossingGauge a q s) (g' := deriv (crossingGauge a q) s)
    ((crossingGauge_hasDerivAt hq a s).deriv) hg.le (hb s) hc
  have hgu := (crossingGauge_bounds ha hq hb hl hr s).2
  nlinarith

theorem crossingGauge_inv_bound {q : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : Continuous q) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a) (s : ℝ) :
    0 < (crossingGauge a q s)⁻¹ ∧ (crossingGauge a q s)⁻¹ ≤ Real.exp (2 * a) := by
  refine ⟨inv_pos.mpr (crossingGauge_pos a q s), ?_⟩
  have h := one_div_le_one_div_of_le (Real.exp_pos (-2 * a))
    (crossingGauge_bounds ha hq hb hl hr s).1
  simpa [one_div, ← Real.exp_neg, neg_mul] using h

theorem crossingGauge_inv_deriv_bound {q : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : Continuous q) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a) (s : ℝ) :
    |deriv (fun r ↦ (crossingGauge a q r)⁻¹) s| ≤
      2 * a * Real.exp (2 * a) := by
  obtain ⟨hg, hgb⟩ := crossingGauge_inv_bound ha hq hb hl hr s
  rw [(crossingGauge_inv_hasDerivAt hq a s).deriv, abs_mul, abs_of_pos hg]
  have hc : |a * Real.tanh (a * s)| ≤ a := by
    rw [abs_mul, abs_of_nonneg ha]
    nlinarith [Real.abs_tanh_lt_one (a * s)]
  have hd : |a * Real.tanh (a * s) - q s| ≤ 2 * a :=
    (abs_sub _ _).trans (by linarith [hb s])
  calc
    _ ≤ (crossingGauge a q s)⁻¹ * (2 * a) :=
      mul_le_mul_of_nonneg_left hd hg.le
    _ ≤ Real.exp (2 * a) * (2 * a) := mul_le_mul_of_nonneg_right hgb (by positivity)
    _ = _ := by ring

abbrev GaugePoint := ℝ × ℝ
abbrev GaugeFibre := ℂ
abbrev GaugeJet := GaugeFibre × GaugeFibre × GaugeFibre

def scalarField (f : ℝ → ℝ) (z : GaugePoint) : GaugeFibre →L[ℝ] GaugeFibre :=
  f z.1 • ContinuousLinearMap.id ℝ GaugeFibre

theorem scalarField_contDiff {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (scalarField f) :=
  (hf.comp contDiff_fst).smul contDiff_const

/-- The derivative is the genuine Frechet derivative of the multiplier field. -/
theorem scalarField_fderiv {f : ℝ → ℝ} {z : GaugePoint}
    (hf : DifferentiableAt ℝ f z.1) (v : GaugePoint) :
    fderiv ℝ (scalarField f) z v =
      (deriv f z.1 * v.1) • ContinuousLinearMap.id ℝ GaugeFibre := by
  have h := (hf.hasDerivAt.comp_hasFDerivAt z
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).smul_const
      (ContinuousLinearMap.id ℝ GaugeFibre)
  change fderiv ℝ (fun y : GaugePoint ↦ (f ∘ Prod.fst) y •
    ContinuousLinearMap.id ℝ GaugeFibre) z v = _
  rw [h.fderiv]
  rfl

theorem scalarField_fderiv_s {f : ℝ → ℝ} {z : GaugePoint}
    (hf : DifferentiableAt ℝ f z.1) :
    fderiv ℝ (scalarField f) z (1, 0) =
      deriv f z.1 • ContinuousLinearMap.id ℝ GaugeFibre := by
  simpa using scalarField_fderiv hf (1, 0)

theorem scalarField_fderiv_t {f : ℝ → ℝ} {z : GaugePoint}
    (hf : DifferentiableAt ℝ f z.1) :
    fderiv ℝ (scalarField f) z (0, 1) = 0 := by
  rw [scalarField_fderiv hf]
  change (deriv f z.1 * (0 : ℝ)) • ContinuousLinearMap.id ℝ GaugeFibre = 0
  rw [mul_zero]
  ext v
  simp

def scalarJetCorrection : GaugeJet →L[ℝ] GaugeJet :=
  (0 : GaugeJet →L[ℝ] GaugeFibre).prod
    ((ContinuousLinearMap.fst ℝ GaugeFibre (GaugeFibre × GaugeFibre)).prod 0)

def scalarJet (g dg : ℝ) : GaugeJet →L[ℝ] GaugeJet :=
  g • ContinuousLinearMap.id ℝ GaugeJet + dg • scalarJetCorrection

theorem scalarJet_apply (g dg : ℝ) (v : GaugeJet) :
    scalarJet g dg v = (g • v.1, g • v.2.1 + dg • v.1, g • v.2.2) := by
  ext <;> simp [scalarJet, scalarJetCorrection]

/-- This is exactly the product-rule symbol used by the native raw-jet field:
value, s derivative, t derivative. -/
theorem scalarJet_eq_fderiv_formula {f : ℝ → ℝ} {z : GaugePoint}
    (hf : DifferentiableAt ℝ f z.1) (v : GaugeJet) :
    scalarJet (f z.1) (deriv f z.1) v =
      (scalarField f z v.1,
       scalarField f z v.2.1 + fderiv ℝ (scalarField f) z (1, 0) v.1,
       scalarField f z v.2.2 + fderiv ℝ (scalarField f) z (0, 1) v.1) := by
  rw [scalarField_fderiv_s hf, scalarField_fderiv_t hf, scalarJet_apply]
  simp [scalarField]

theorem scalarJetCorrection_norm_le : ‖scalarJetCorrection‖ ≤ 1 := by
  rw [scalarJetCorrection, ContinuousLinearMap.opNorm_prod, Prod.norm_def,
    ContinuousLinearMap.opNorm_prod, Prod.norm_def]
  simp

theorem scalarJet_norm_le (g dg : ℝ) : ‖scalarJet g dg‖ ≤ |g| + |dg| := by
  calc
    _ ≤ ‖g • ContinuousLinearMap.id ℝ GaugeJet‖ + ‖dg • scalarJetCorrection‖ :=
      norm_add_le _ _
    _ = |g| + |dg| * ‖scalarJetCorrection‖ := by
      simp [norm_smul, Real.norm_eq_abs]
    _ ≤ |g| + |dg| := by
      nlinarith [scalarJetCorrection_norm_le, abs_nonneg dg]

theorem scalarField_maps_subspace (f : ℝ → ℝ) (z : GaugePoint)
    (P : Submodule ℝ GaugeFibre) : MapsTo (scalarField f z) P P := by
  intro v hv
  exact P.smul_mem (f z.1) hv

theorem scalarField_memLp_top {f : ℝ → ℝ} (hf : Continuous f)
    {C : ℝ} (hb : ∀ s, |f s| ≤ C) (μ : Measure GaugePoint) :
    MemLp (scalarField f) ∞ μ := by
  have hc : Continuous (scalarField f) :=
    (hf.comp continuous_fst).smul continuous_const
  apply memLp_top_of_bound hc.aestronglyMeasurable C
  exact Filter.Eventually.of_forall fun z ↦ by simpa [scalarField, norm_smul] using hb z.1

theorem scalarJet_memLp_top {f : ℝ → ℝ} (hf : ContDiff ℝ ∞ f)
    {C D : ℝ} (hb : ∀ s, |f s| ≤ C) (hdb : ∀ s, |deriv f s| ≤ D)
    (μ : Measure GaugePoint) :
    MemLp (fun z : GaugePoint ↦ scalarJet (f z.1) (deriv f z.1)) ∞ μ := by
  have hd : Continuous (deriv f) := (contDiff_infty_iff_deriv.mp hf).2.continuous
  have hc : Continuous (fun z : GaugePoint ↦ scalarJet (f z.1) (deriv f z.1)) :=
    ((hf.continuous.comp continuous_fst).smul continuous_const).add
      ((hd.comp continuous_fst).smul continuous_const)
  apply memLp_top_of_bound hc.aestronglyMeasurable (C + D)
  exact Filter.Eventually.of_forall fun z ↦
    (scalarJet_norm_le _ _).trans (add_le_add (hb z.1) (hdb z.1))

/-- The actual field and its full raw-jet coefficient are essentially bounded,
for every measure on the ordinary strip coordinate plane. -/
theorem crossingGauge_field_memLp {q : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : ContDiff ℝ ∞ q) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a)
    (μ : Measure GaugePoint) :
    MemLp (scalarField (crossingGauge a q)) ∞ μ ∧
    MemLp (fun z : GaugePoint ↦
      scalarJet (crossingGauge a q z.1) (deriv (crossingGauge a q) z.1)) ∞ μ := by
  have hbound : ∀ s, |crossingGauge a q s| ≤ 2 := fun s ↦ by
    rw [abs_of_pos (crossingGauge_pos a q s)]
    exact (crossingGauge_bounds ha hq.continuous hb hl hr s).2
  exact ⟨scalarField_memLp_top (crossingGauge_contDiff hq a).continuous hbound μ,
    scalarJet_memLp_top (crossingGauge_contDiff hq a) hbound
      (crossingGauge_deriv_bound ha hq.continuous hb hl hr) μ⟩

theorem crossingGauge_inv_field_memLp {q : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : ContDiff ℝ ∞ q) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a)
    (μ : Measure GaugePoint) :
    MemLp (scalarField (fun s ↦ (crossingGauge a q s)⁻¹)) ∞ μ ∧
    MemLp (fun z : GaugePoint ↦ scalarJet ((crossingGauge a q z.1)⁻¹)
      (deriv (fun s ↦ (crossingGauge a q s)⁻¹) z.1)) ∞ μ := by
  have hbound : ∀ s, |(crossingGauge a q s)⁻¹| ≤ Real.exp (2 * a) := fun s ↦ by
    obtain ⟨hp, hb'⟩ := crossingGauge_inv_bound ha hq.continuous hb hl hr s
    rwa [abs_of_pos hp]
  exact ⟨scalarField_memLp_top (crossingGauge_inv_contDiff hq a).continuous hbound μ,
    scalarJet_memLp_top (crossingGauge_inv_contDiff hq a) hbound
      (crossingGauge_inv_deriv_bound ha hq.continuous hb hl hr) μ⟩

/-- The literal native three-slot first-jet formula, expressed independently of
the native Floer imports. Its field has actual Frechet derivative slots. -/
def fibreJet (A : GaugePoint → GaugeFibre →L[ℝ] GaugeFibre)
    (z : GaugePoint) : GaugeJet →L[ℝ] GaugeJet :=
  let value := ContinuousLinearMap.fst ℝ GaugeFibre (GaugeFibre × GaugeFibre)
  let ds := (ContinuousLinearMap.fst ℝ GaugeFibre GaugeFibre).comp
    (ContinuousLinearMap.snd ℝ GaugeFibre (GaugeFibre × GaugeFibre))
  let dt := (ContinuousLinearMap.snd ℝ GaugeFibre GaugeFibre).comp
    (ContinuousLinearMap.snd ℝ GaugeFibre (GaugeFibre × GaugeFibre))
  ((A z).comp value).prod
    (((A z).comp ds + (fderiv ℝ A z (1, 0)).comp value).prod
      ((A z).comp dt + (fderiv ℝ A z (0, 1)).comp value))

theorem fibreJet_scalarField {f : ℝ → ℝ} {z : GaugePoint}
    (hf : DifferentiableAt ℝ f z.1) :
    fibreJet (scalarField f) z = scalarJet (f z.1) (deriv f z.1) := by
  apply ContinuousLinearMap.ext
  exact fun v ↦ (scalarJet_eq_fderiv_formula hf v).symm

theorem crossingGauge_fibreJet_memLp {q : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : ContDiff ℝ ∞ q) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a)
    (μ : Measure GaugePoint) :
    MemLp (fibreJet (scalarField (crossingGauge a q))) ∞ μ ∧
    MemLp (fibreJet (scalarField (fun s ↦ (crossingGauge a q s)⁻¹))) ∞ μ := by
  have hg : Differentiable ℝ (crossingGauge a q) :=
    (crossingGauge_contDiff hq a).differentiable (by simp)
  have hi : Differentiable ℝ (fun s ↦ (crossingGauge a q s)⁻¹) :=
    (crossingGauge_inv_contDiff hq a).differentiable (by simp)
  have heq : fibreJet (scalarField (crossingGauge a q)) =
      fun z : GaugePoint ↦ scalarJet (crossingGauge a q z.1)
        (deriv (crossingGauge a q) z.1) :=
    funext fun z ↦ fibreJet_scalarField (hg z.1)
  have hieq : fibreJet (scalarField (fun s ↦ (crossingGauge a q s)⁻¹)) =
      fun z : GaugePoint ↦ scalarJet ((crossingGauge a q z.1)⁻¹)
        (deriv (fun s ↦ (crossingGauge a q s)⁻¹) z.1) :=
    funext fun z ↦ fibreJet_scalarField (hi z.1)
  rw [heq, hieq]
  exact ⟨(crossingGauge_field_memLp ha hq hb hl hr μ).2,
    (crossingGauge_inv_field_memLp ha hq hb hl hr μ).2⟩

theorem crossingGauge_fields_inverse (a : ℝ) (q : ℝ → ℝ) (z : GaugePoint) (v : ℂ) :
    scalarField (fun s ↦ (crossingGauge a q s)⁻¹) z
        (scalarField (crossingGauge a q) z v) = v ∧
    scalarField (crossingGauge a q) z
        (scalarField (fun s ↦ (crossingGauge a q s)⁻¹) z v) = v := by
  have hg := (crossingGauge_pos a q z.1).ne'
  simp [scalarField, hg]

def scalarCRJet (c : ℝ) (v : GaugeJet) : ℂ :=
  v.2.1 + Complex.I * v.2.2 + (c : ℂ) * v.1

/-- Exact CR intertwining at the actual first-jet level. The derivative of the
integral-defined multiplier is proved above, not supplied as a hypothesis. -/
theorem crossingGauge_firstJet_intertwines {q : ℝ → ℝ} (hq : Continuous q)
    (a : ℝ) (z : GaugePoint) (v : GaugeJet) :
    scalarCRJet (a * Real.tanh (a * z.1))
        (fibreJet (scalarField (crossingGauge a q)) z v) =
      scalarField (crossingGauge a q) z (scalarCRJet (q z.1) v) := by
  rw [fibreJet_scalarField (crossingGauge_hasDerivAt hq a z.1).differentiableAt,
    scalarJet_apply, (crossingGauge_hasDerivAt hq a z.1).deriv]
  simp only [scalarCRJet, scalarField, smul_apply,
    ContinuousLinearMap.id_apply, Complex.real_smul]
  push_cast
  ring

def ordinaryJet (u : GaugePoint → ℂ) (z : GaugePoint) : GaugeJet :=
  (u z, fderiv ℝ u z (1, 0), fderiv ℝ u z (0, 1))

/-- The multiplier acts on a genuine differentiable section by the displayed
three-slot product rule. Multiplication by any scalar weight commutes with it. -/
theorem fibreJet_product_rule {f : ℝ → ℝ} {u : GaugePoint → ℂ} {z : GaugePoint}
    (hf : DifferentiableAt ℝ f z.1) (hu : DifferentiableAt ℝ u z) :
    ordinaryJet (fun w ↦ scalarField f w (u w)) z =
      fibreJet (scalarField f) z (ordinaryJet u z) := by
  have hA : DifferentiableAt ℝ (scalarField f) z :=
    (hf.hasDerivAt.comp_hasFDerivAt z
      (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt).differentiableAt.smul_const _
  have hd := (hA.hasFDerivAt.clm_apply hu.hasFDerivAt).fderiv
  simp only [ordinaryJet, hd, fibreJet, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.comp_apply, add_apply,
    ContinuousLinearMap.flip_apply]
  rfl

theorem fibreJet_weighted_product_rule {f : ℝ → ℝ} {u : GaugePoint → ℂ} {z : GaugePoint}
    (hf : DifferentiableAt ℝ f z.1) (hu : DifferentiableAt ℝ u z) (weight : ℝ) :
    weight • ordinaryJet (fun w ↦ scalarField f w (u w)) z =
      fibreJet (scalarField f) z (weight • ordinaryJet u z) := by
  rw [fibreJet_product_rule hf hu, map_smul]

theorem crossingGauge_fibreJets_inverse {q : ℝ → ℝ} (hq : Continuous q)
    (a : ℝ) (z : GaugePoint) (v : GaugeJet) :
    fibreJet (scalarField (fun s ↦ (crossingGauge a q s)⁻¹)) z
        (fibreJet (scalarField (crossingGauge a q)) z v) = v := by
  rw [fibreJet_scalarField (crossingGauge_inv_hasDerivAt hq a z.1).differentiableAt,
    fibreJet_scalarField (crossingGauge_hasDerivAt hq a z.1).differentiableAt,
    scalarJet_apply, scalarJet_apply,
    (crossingGauge_hasDerivAt hq a z.1).deriv,
    (crossingGauge_inv_hasDerivAt hq a z.1).deriv]
  have hg := (crossingGauge_pos a q z.1).ne'
  ext <;> simp [Complex.real_smul, hg]
  ring

theorem crossingGauge_fibreJets_inverse_right {q : ℝ → ℝ} (hq : Continuous q)
    (a : ℝ) (z : GaugePoint) (v : GaugeJet) :
    fibreJet (scalarField (crossingGauge a q)) z
        (fibreJet (scalarField (fun s ↦ (crossingGauge a q s)⁻¹)) z v) = v := by
  rw [fibreJet_scalarField (crossingGauge_hasDerivAt hq a z.1).differentiableAt,
    fibreJet_scalarField (crossingGauge_inv_hasDerivAt hq a z.1).differentiableAt,
    scalarJet_apply, scalarJet_apply,
    (crossingGauge_hasDerivAt hq a z.1).deriv,
    (crossingGauge_inv_hasDerivAt hq a z.1).deriv]
  have hg := (crossingGauge_pos a q z.1).ne'
  ext <;> simp [Complex.real_smul, hg]
  ring

/-- A genuine continuous linear equivalence of the three ordinary jet slots.
Its inverse is the jet field of the reciprocal, including its s derivative. -/
def crossingGaugeJetEquiv {q : ℝ → ℝ} (hq : Continuous q) (a : ℝ) (z : GaugePoint) :
    GaugeJet ≃L[ℝ] GaugeJet :=
  ContinuousLinearEquiv.equivOfInverse
    (fibreJet (scalarField (crossingGauge a q)) z)
    (fibreJet (scalarField (fun s ↦ (crossingGauge a q s)⁻¹)) z)
    (crossingGauge_fibreJets_inverse hq a z)
    (crossingGauge_fibreJets_inverse_right hq a z)

theorem crossingGaugeJetEquiv_norm_bound {q : ℝ → ℝ} {a : ℝ} (ha : 0 ≤ a)
    (hq : Continuous q) (hb : ∀ s, |q s| ≤ a)
    (hl : ∀ s ≤ -1, q s = -a) (hr : ∀ s ≥ 1, q s = a) (z : GaugePoint) :
    ‖(crossingGaugeJetEquiv hq a z).toContinuousLinearMap‖ ≤ 2 + 4 * a ∧
      ‖(crossingGaugeJetEquiv hq a z).symm.toContinuousLinearMap‖ ≤
        (1 + 2 * a) * Real.exp (2 * a) := by
  change ‖fibreJet (scalarField (crossingGauge a q)) z‖ ≤ 2 + 4 * a ∧
    ‖fibreJet (scalarField (fun s ↦ (crossingGauge a q s)⁻¹)) z‖ ≤
      (1 + 2 * a) * Real.exp (2 * a)
  rw [fibreJet_scalarField (crossingGauge_hasDerivAt hq a z.1).differentiableAt,
    fibreJet_scalarField (crossingGauge_inv_hasDerivAt hq a z.1).differentiableAt]
  constructor
  · apply (scalarJet_norm_le _ _).trans
    rw [abs_of_pos (crossingGauge_pos a q z.1)]
    exact add_le_add (crossingGauge_bounds ha hq hb hl hr z.1).2
      (crossingGauge_deriv_bound ha hq hb hl hr z.1)
  · apply (scalarJet_norm_le _ _).trans
    obtain ⟨hp, hbound⟩ := crossingGauge_inv_bound ha hq hb hl hr z.1
    rw [abs_of_pos hp]
    have hd := crossingGauge_inv_deriv_bound ha hq hb hl hr z.1
    nlinarith

end JainFirst.Simplification13
