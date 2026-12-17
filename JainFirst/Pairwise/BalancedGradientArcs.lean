module

public import JainFirst.Floer.StripDomain
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.Calculus.FDeriv.Prod
public import Mathlib.MeasureTheory.Integral.IntegralEqImproper
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic

@[expose] public section

/-! Actual gradient arcs and the genuine pointwise derivative of the balanced residual. -/

noncomputable section

open Set Filter MeasureTheory
open scoped Topology ContDiff

namespace JainFirst.Simplification14

set_option maxHeartbeats 800000

def positiveGradientAngle (ε s : ℝ) : ℝ :=
  2 * Real.arctan (Real.exp (ε * s))

def negativeGradientAngle (ε s : ℝ) : ℝ := -positiveGradientAngle ε s

theorem contDiff_positiveGradientAngle (ε : ℝ) :
    ContDiff ℝ ∞ (positiveGradientAngle ε) :=
  contDiff_const.mul ((contDiff_const.mul contDiff_id).exp.arctan)

theorem positiveGradientAngle_range (ε s : ℝ) :
    0 < positiveGradientAngle ε s ∧ positiveGradientAngle ε s < Real.pi := by
  have hp := Real.arctan_pos.mpr (Real.exp_pos (ε * s))
  have ht := Real.arctan_lt_pi_div_two (Real.exp (ε * s))
  dsimp [positiveGradientAngle]
  constructor <;> linarith

theorem sin_positiveGradientAngle (ε s : ℝ) :
    Real.sin (positiveGradientAngle ε s) = 1 / Real.cosh (ε * s) := by
  have he := (Real.exp_pos (ε * s)).ne'
  have hd : 0 < 1 + Real.exp (ε * s) ^ 2 := by positivity
  have hs := (Real.sqrt_pos.mpr hd).ne'
  have hsq := Real.sq_sqrt hd.le
  rw [positiveGradientAngle, Real.sin_two_mul, Real.sin_arctan, Real.cos_arctan,
    Real.cosh_eq, Real.exp_neg]
  field_simp
  nlinarith

theorem cos_positiveGradientAngle (ε s : ℝ) :
    Real.cos (positiveGradientAngle ε s) = -Real.tanh (ε * s) := by
  have he := (Real.exp_pos (ε * s)).ne'
  have hd : 0 < 1 + Real.exp (ε * s) ^ 2 := by positivity
  rw [positiveGradientAngle, Real.cos_two_mul, Real.cos_sq_arctan,
    Real.tanh_eq_sinh_div_cosh, Real.sinh_eq, Real.cosh_eq, Real.exp_neg]
  field_simp
  ring

theorem hasDerivAt_positiveGradientAngle (ε s : ℝ) :
    HasDerivAt (positiveGradientAngle ε) (ε / Real.cosh (ε * s)) s := by
  have h := (((hasDerivAt_id s).const_mul ε).exp.arctan).const_mul 2
  convert h using 1 <;> try rfl
  have he := (Real.exp_pos (ε * s)).ne'
  have hd : 0 < 1 + Real.exp (ε * s) ^ 2 := by positivity
  simp only [id_eq, mul_one]
  rw [Real.cosh_eq, Real.exp_neg]
  field_simp
  ring

theorem positiveGradientAngle_ode (ε s : ℝ) :
    deriv (positiveGradientAngle ε) s = ε * Real.sin (positiveGradientAngle ε s) := by
  rw [(hasDerivAt_positiveGradientAngle ε s).deriv, sin_positiveGradientAngle]
  ring

theorem negativeGradientAngle_ode (ε s : ℝ) :
    deriv (negativeGradientAngle ε) s = ε * Real.sin (negativeGradientAngle ε s) := by
  have h : HasDerivAt (negativeGradientAngle ε) (-(ε / Real.cosh (ε * s))) s :=
    (hasDerivAt_positiveGradientAngle ε s).neg
  rw [h.deriv, negativeGradientAngle, Real.sin_neg, sin_positiveGradientAngle]
  ring

theorem cos_negativeGradientAngle (ε s : ℝ) :
    Real.cos (negativeGradientAngle ε s) = -Real.tanh (ε * s) := by
  rw [negativeGradientAngle, Real.cos_neg, cos_positiveGradientAngle]

theorem positiveGradientAngle_strictMono {ε : ℝ} (hε : 0 < ε) :
    StrictMono (positiveGradientAngle ε) := by
  apply strictMono_of_deriv_pos
  intro s
  rw [(hasDerivAt_positiveGradientAngle ε s).deriv]
  exact div_pos hε (Real.cosh_pos _)

theorem positiveGradientAngle_atBot {ε : ℝ} (hε : 0 < ε) :
    Tendsto (positiveGradientAngle ε) atBot (𝓝 0) := by
  unfold positiveGradientAngle
  have he := Real.tendsto_exp_atBot.comp (tendsto_id.const_mul_atBot hε)
  have h := (Real.continuous_arctan.continuousAt.tendsto.comp he).const_mul 2
  simpa only [Function.comp_apply, id_eq,
    Real.arctan_zero, mul_zero] using h

theorem positiveGradientAngle_atTop {ε : ℝ} (hε : 0 < ε) :
    Tendsto (positiveGradientAngle ε) atTop (𝓝 Real.pi) := by
  unfold positiveGradientAngle
  have he := Real.tendsto_exp_atTop.comp (tendsto_id.const_mul_atTop hε)
  have h := ((tendsto_nhds_of_tendsto_nhdsWithin Real.tendsto_arctan_atTop).comp he).const_mul 2
  simpa only [Function.comp_apply, id_eq,
    mul_div_cancel₀ _ (show (2 : ℝ) ≠ 0 by norm_num)] using h

def gradientEnergyDensity (ε s : ℝ) : ℝ := (ε / Real.cosh (ε * s)) ^ 2

def gradientEnergyPrimitive (ε s : ℝ) : ℝ :=
  -ε * Real.cos (positiveGradientAngle ε s)

theorem continuous_gradientEnergyDensity (ε : ℝ) : Continuous (gradientEnergyDensity ε) :=
  (continuous_const.div (Real.continuous_cosh.comp (continuous_const.mul continuous_id))
    (fun s ↦ (Real.cosh_pos (ε * s)).ne')).pow 2

theorem hasDerivAt_gradientEnergyPrimitive (ε s : ℝ) :
    HasDerivAt (gradientEnergyPrimitive ε) (gradientEnergyDensity ε s) s := by
  have h := ((hasDerivAt_positiveGradientAngle ε s).cos).const_mul (-ε)
  convert h using 1 <;> try rfl
  rw [sin_positiveGradientAngle]
  dsimp [gradientEnergyDensity]
  ring

theorem gradientEnergyPrimitive_atBot {ε : ℝ} (hε : 0 < ε) :
    Tendsto (gradientEnergyPrimitive ε) atBot (𝓝 (-ε)) := by
  unfold gradientEnergyPrimitive
  have h := (Real.continuous_cos.continuousAt.tendsto.comp
    (positiveGradientAngle_atBot hε)).const_mul (-ε)
  simpa only [Function.comp_apply, Real.cos_zero, mul_one] using h

theorem gradientEnergyPrimitive_atTop {ε : ℝ} (hε : 0 < ε) :
    Tendsto (gradientEnergyPrimitive ε) atTop (𝓝 ε) := by
  unfold gradientEnergyPrimitive
  have h := (Real.continuous_cos.continuousAt.tendsto.comp
    (positiveGradientAngle_atTop hε)).const_mul (-ε)
  simpa only [Function.comp_apply, Real.cos_pi, mul_neg_one, neg_neg] using h

theorem intervalIntegral_gradientEnergyDensity (ε a b : ℝ) :
    ∫ s in a..b, gradientEnergyDensity ε s =
      gradientEnergyPrimitive ε b - gradientEnergyPrimitive ε a :=
  intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun s _ ↦ hasDerivAt_gradientEnergyPrimitive ε s)
    ((continuous_gradientEnergyDensity ε).intervalIntegrable _ _)

theorem integrable_gradientEnergyDensity {ε : ℝ} (hε : 0 ≤ ε) :
    Integrable (gradientEnergyDensity ε) := by
  apply integrable_of_intervalIntegral_norm_bounded (2 * ε)
    (a := fun r : ℝ ↦ -r) (b := id) (l := atTop)
  · intro r
    exact ((continuous_gradientEnergyDensity ε).integrableOn_Icc).mono_set Ioc_subset_Icc_self
  · exact tendsto_neg_atTop_atBot
  · exact tendsto_id
  · apply Filter.Eventually.of_forall
    intro r
    have he (s : ℝ) : ‖gradientEnergyDensity ε s‖ = gradientEnergyDensity ε s :=
      Real.norm_of_nonneg (sq_nonneg _)
    simp_rw [he]
    rw [intervalIntegral_gradientEnergyDensity]
    dsimp [gradientEnergyPrimitive]
    have h1 := mul_le_mul_of_nonneg_left (Real.neg_one_le_cos (positiveGradientAngle ε r)) hε
    have h2 := mul_le_mul_of_nonneg_left (Real.cos_le_one (positiveGradientAngle ε (-r))) hε
    linarith

/-- Both local gradient arcs have exact one-dimensional energy 2ε. -/
theorem integral_gradientEnergyDensity {ε : ℝ} (hε : 0 < ε) :
    ∫ s, gradientEnergyDensity ε s = 2 * ε := by
  have h := integral_of_hasDerivAt_of_tendsto
    (hasDerivAt_gradientEnergyPrimitive ε) (integrable_gradientEnergyDensity hε.le)
    (gradientEnergyPrimitive_atBot hε) (gradientEnergyPrimitive_atTop hε)
  convert h using 1; ring

theorem native_stripMeasure_eq_prod :
    (volume.restrict Floer.openStrip : Measure (ℝ × ℝ)) =
      (volume : Measure ℝ).prod (volume.restrict (Ioo (0 : ℝ) 1)) := by
  have hs : Floer.openStrip = (univ : Set ℝ) ×ˢ Ioo (0 : ℝ) 1 := by
    ext z
    simp [Floer.openStrip]
  rw [hs, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]

theorem integrable_stripGradientEnergy {ε : ℝ} (hε : 0 ≤ ε) :
    Integrable (fun z : ℝ × ℝ ↦ gradientEnergyDensity ε z.1)
      (volume.restrict Floer.openStrip) := by
  rw [native_stripMeasure_eq_prod]
  exact (integrable_gradientEnergyDensity hε).comp_fst _

theorem integral_stripGradientEnergy {ε : ℝ} (hε : 0 < ε) :
    ∫ z : ℝ × ℝ in Floer.openStrip, gradientEnergyDensity ε z.1 = 2 * ε := by
  rw [native_stripMeasure_eq_prod, integral_fun_fst, integral_gradientEnergyDensity hε]
  simp [Measure.real]

abbrev GradientPlane := ℝ × ℝ

/-- The zeroth-order part of the actual local Floer residual. -/
def balancedForce (ε : ℝ) (z : GradientPlane) : GradientPlane :=
  (-ε * Real.sin z.1 * Real.cos z.2,
   -ε * Real.cos z.1 * Real.sin z.2)

/-- Its actual Frechet derivative at every real boundary point is scalar. -/
theorem hasFDerivAt_balancedForce_real (ε q : ℝ) :
    HasFDerivAt (balancedForce ε)
      ((-ε * Real.cos q) • ContinuousLinearMap.id ℝ GradientPlane) (q, 0) := by
  have hs := hasFDerivAt_fst (𝕜 := ℝ) (p := (q, (0 : ℝ)))
  have ht := hasFDerivAt_snd (𝕜 := ℝ) (p := (q, (0 : ℝ)))
  have h1 := (hs.sin.const_mul (-ε)).mul ht.cos
  have h2 := (hs.cos.const_mul (-ε)).mul ht.sin
  unfold balancedForce
  convert h1.prodMk h2 using 1
  ext <;> simp

theorem balancedForce_positive_arc (ε s : ℝ) :
    balancedForce ε (positiveGradientAngle ε s, 0) =
      (-(ε / Real.cosh (ε * s)), 0) := by
  simp [balancedForce, sin_positiveGradientAngle]
  ring

theorem balancedForce_negative_arc (ε s : ℝ) :
    balancedForce ε (negativeGradientAngle ε s, 0) =
      (ε / Real.cosh (ε * s), 0) := by
  simp [balancedForce, negativeGradientAngle, sin_positiveGradientAngle]
  ring

theorem hasFDerivAt_balancedForce_positive_arc (ε s : ℝ) :
    HasFDerivAt (balancedForce ε)
      ((ε * Real.tanh (ε * s)) • ContinuousLinearMap.id ℝ GradientPlane)
      (positiveGradientAngle ε s, 0) := by
  simpa only [cos_positiveGradientAngle, neg_mul_neg] using
    hasFDerivAt_balancedForce_real ε (positiveGradientAngle ε s)

theorem hasFDerivAt_balancedForce_negative_arc (ε s : ℝ) :
    HasFDerivAt (balancedForce ε)
      ((ε * Real.tanh (ε * s)) • ContinuousLinearMap.id ℝ GradientPlane)
      (negativeGradientAngle ε s, 0) := by
  simpa only [cos_negativeGradientAngle, neg_mul_neg] using
    hasFDerivAt_balancedForce_real ε (negativeGradientAngle ε s)

def positiveGradientStrip (ε : ℝ) (z : GradientPlane) : GradientPlane :=
  (positiveGradientAngle ε z.1, 0)

def negativeGradientStrip (ε : ℝ) (z : GradientPlane) : GradientPlane :=
  (negativeGradientAngle ε z.1, 0)

theorem contDiff_positiveGradientStrip (ε : ℝ) :
    ContDiff ℝ ∞ (positiveGradientStrip ε) :=
  ((contDiff_positiveGradientAngle ε).comp contDiff_fst).prodMk contDiff_const

theorem contDiff_negativeGradientStrip (ε : ℝ) :
    ContDiff ℝ ∞ (negativeGradientStrip ε) :=
  (((contDiff_positiveGradientAngle ε).neg).comp contDiff_fst).prodMk contDiff_const

theorem positiveGradientStrip_partials (ε : ℝ) (z : GradientPlane) :
    fderiv ℝ (positiveGradientStrip ε) z (1, 0) = (ε / Real.cosh (ε * z.1), 0) ∧
      fderiv ℝ (positiveGradientStrip ε) z (0, 1) = 0 := by
  have h := ((hasDerivAt_positiveGradientAngle ε z.1).hasFDerivAt.comp z
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z))).prodMk (hasFDerivAt_const (0 : ℝ) z)
  change HasFDerivAt (positiveGradientStrip ε) _ z at h
  rw [h.fderiv]
  simp

theorem negativeGradientStrip_partials (ε : ℝ) (z : GradientPlane) :
    fderiv ℝ (negativeGradientStrip ε) z (1, 0) = (-(ε / Real.cosh (ε * z.1)), 0) ∧
      fderiv ℝ (negativeGradientStrip ε) z (0, 1) = 0 := by
  have h := (((hasDerivAt_positiveGradientAngle ε z.1).neg).hasFDerivAt.comp z
    (hasFDerivAt_fst (𝕜 := ℝ) (p := z))).prodMk (hasFDerivAt_const (0 : ℝ) z)
  change HasFDerivAt (negativeGradientStrip ε) _ z at h
  rw [h.fderiv]
  simp

def planeComplexStructure (v : GradientPlane) : GradientPlane := (-v.2, v.1)

/-- The actual local Floer residual, using genuine derivatives of the map. -/
def balancedStripResidual (ε : ℝ) (u : GradientPlane → GradientPlane)
    (z : GradientPlane) : GradientPlane :=
  fderiv ℝ u z (1, 0) + planeComplexStructure (fderiv ℝ u z (0, 1)) +
    balancedForce ε (u z)

theorem positiveGradientStrip_equation (ε : ℝ) (z : GradientPlane) :
    balancedStripResidual ε (positiveGradientStrip ε) z = 0 := by
  unfold balancedStripResidual
  rw [(positiveGradientStrip_partials ε z).1, (positiveGradientStrip_partials ε z).2]
  change _ + planeComplexStructure 0 +
    balancedForce ε (positiveGradientAngle ε z.1, 0) = 0
  rw [balancedForce_positive_arc]
  simp [planeComplexStructure]

theorem negativeGradientStrip_equation (ε : ℝ) (z : GradientPlane) :
    balancedStripResidual ε (negativeGradientStrip ε) z = 0 := by
  unfold balancedStripResidual
  rw [(negativeGradientStrip_partials ε z).1, (negativeGradientStrip_partials ε z).2]
  change _ + planeComplexStructure 0 +
    balancedForce ε (negativeGradientAngle ε z.1, 0) = 0
  rw [balancedForce_negative_arc]
  simp [planeComplexStructure]

theorem positiveGradientStrip_energy_density (ε : ℝ) (z : GradientPlane) :
    ‖fderiv ℝ (positiveGradientStrip ε) z (1, 0)‖ ^ 2 = gradientEnergyDensity ε z.1 := by
  rw [(positiveGradientStrip_partials ε z).1]
  rw [Prod.norm_mk, norm_zero, Real.norm_eq_abs, max_eq_left (abs_nonneg _), sq_abs]
  rfl

theorem negativeGradientStrip_energy_density (ε : ℝ) (z : GradientPlane) :
    ‖fderiv ℝ (negativeGradientStrip ε) z (1, 0)‖ ^ 2 = gradientEnergyDensity ε z.1 := by
  rw [(negativeGradientStrip_partials ε z).1]
  rw [Prod.norm_mk, norm_zero, Real.norm_eq_abs, abs_neg, max_eq_left (abs_nonneg _), sq_abs]
  rfl

theorem positiveGradientStrip_finite_energy {ε : ℝ} (hε : 0 ≤ ε) :
    Integrable (fun z : GradientPlane ↦ ‖fderiv ℝ (positiveGradientStrip ε) z (1, 0)‖ ^ 2)
      (volume.restrict Floer.openStrip) := by
  simpa only [positiveGradientStrip_energy_density] using integrable_stripGradientEnergy hε

theorem negativeGradientStrip_finite_energy {ε : ℝ} (hε : 0 ≤ ε) :
    Integrable (fun z : GradientPlane ↦ ‖fderiv ℝ (negativeGradientStrip ε) z (1, 0)‖ ^ 2)
      (volume.restrict Floer.openStrip) := by
  simpa only [negativeGradientStrip_energy_density] using integrable_stripGradientEnergy hε

theorem positiveGradientStrip_energy {ε : ℝ} (hε : 0 < ε) :
    ∫ z : GradientPlane in Floer.openStrip,
      ‖fderiv ℝ (positiveGradientStrip ε) z (1, 0)‖ ^ 2 = 2 * ε := by
  simpa only [positiveGradientStrip_energy_density] using integral_stripGradientEnergy hε

theorem negativeGradientStrip_energy {ε : ℝ} (hε : 0 < ε) :
    ∫ z : GradientPlane in Floer.openStrip,
      ‖fderiv ℝ (negativeGradientStrip ε) z (1, 0)‖ ^ 2 = 2 * ε := by
  simpa only [negativeGradientStrip_energy_density] using integral_stripGradientEnergy hε

end JainFirst.Simplification14
