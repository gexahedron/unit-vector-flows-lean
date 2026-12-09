module

public import JainFirst.StripGluingCoefficients
public import JainFirst.Floer.V4.PinnedEnds
import all JainFirst.Floer.V4.PinnedEnds
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Exponential weights and the strip jet norm

Multiplying a section by an exponential also changes its longitudinal derivative.
The resulting triangular map on jets and its inverse both have norm at most
`1 + |rate|`. The constants do not depend on the origin of the end coordinate.
We also record the exact change in the pinned growing multiplier under translation.
These factors must be retained when comparing component and glued norm charts.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open TauCeti.StripSobolev
open scoped ENNReal Topology

namespace JainFirst.StripGluing

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem norm_shearedJet_le (c : ℝ) (q : V × V × V) :
    ‖(q.1, q.2.1 + c • q.1, q.2.2)‖ ≤ (1 + |c|) * ‖q‖ := by
  have h₀ := norm_fst_le q
  have h₁ := (norm_fst_le q.2).trans (norm_snd_le q)
  have h₂ := (norm_snd_le q.2).trans (norm_snd_le q)
  have hq : ‖q‖ ≤ (1 + |c|) * ‖q‖ := by nlinarith [abs_nonneg c, norm_nonneg q]
  rw [Prod.norm_def, Prod.norm_def]
  refine max_le (h₀.trans hq) (max_le ?_ (h₂.trans hq))
  calc
    ‖q.2.1 + c • q.1‖ ≤ ‖q.2.1‖ + |c| * ‖q.1‖ := by
      simpa only [norm_smul, Real.norm_eq_abs] using norm_add_le q.2.1 (c • q.1)
    _ ≤ ‖q‖ + |c| * ‖q‖ := by gcongr
    _ = _ := by ring

/-- The triangular change from a weighted classical jet to the jet of the weighted section.
The scalar is the logarithmic derivative of the weight in the longitudinal direction. -/
@[expose] def jetWeightShear (c : ℝ) : V × V × V →L[ℝ] V × V × V :=
  (ContinuousLinearMap.fst ℝ V (V × V)).prod
    ((((ContinuousLinearMap.fst ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))) +
      c • ContinuousLinearMap.fst ℝ V (V × V)).prod
        ((ContinuousLinearMap.snd ℝ V V).comp (ContinuousLinearMap.snd ℝ V (V × V))))

/-- The shear changes only the longitudinal derivative. -/
@[simp]
theorem jetWeightShear_apply (c : ℝ) (q : V × V × V) :
    jetWeightShear c q = (q.1, q.2.1 + c • q.1, q.2.2) := by
  simp only [jetWeightShear, ContinuousLinearMap.prod_apply, ContinuousLinearMap.comp_apply,
    add_apply, smul_apply, ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd']

/-- The shear bound is independent of the location of an end coordinate. -/
theorem norm_jetWeightShear_le (c : ℝ) :
    ‖jetWeightShear (V := V) c‖ ≤ 1 + |c| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro q
  simpa only [jetWeightShear_apply] using norm_shearedJet_le c q

/-- The inverse shear has the opposite logarithmic derivative. -/
theorem jetWeightShear_neg_apply (c : ℝ) (q : V × V × V) :
    jetWeightShear (-c) (jetWeightShear c q) = q := by
  ext <;> simp

/-- Exponential multiplication has an invertible, uniformly controlled action on jets. -/
def jetWeightShearEquiv (c : ℝ) : (V × V × V) ≃L[ℝ] (V × V × V) where
  toLinearMap := (jetWeightShear c).toLinearMap
  invFun := jetWeightShear (-c)
  left_inv := jetWeightShear_neg_apply c
  right_inv q := by
    change jetWeightShear c (jetWeightShear (-c) q) = q
    simpa only [neg_neg] using jetWeightShear_neg_apply (-c) q
  continuous_toFun := (jetWeightShear c).continuous
  continuous_invFun := (jetWeightShear (-c)).continuous

/-- The same norm bound holds after completion in any strip `Lᵖ` norm. -/
theorem norm_jetWeightShear_compLpL_le (p : ℝ≥0∞) [Fact (1 ≤ p)] (c : ℝ) :
    ‖(jetWeightShear (V := V) c).compLpL p stripMeasure‖ ≤ 1 + |c| :=
  (ContinuousLinearMap.norm_compLpL_le _).trans (norm_jetWeightShear_le c)

/-- The exact product rule for the exponential weight, with an arbitrary translated origin.
This identity includes the derivative of the weight in the actual first-order jet. -/
theorem jet_exp_weight (c a : ℝ) {ξ : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hξ : DifferentiableAt ℝ ξ z) :
    jet (fun q : ℝ × ℝ ↦ Real.exp (c * (q.1 - a)) • ξ q) z =
      jetWeightShear c (Real.exp (c * (z.1 - a)) • jet ξ z) := by
  have hw : HasFDerivAt (fun q : ℝ × ℝ ↦ Real.exp (c * (q.1 - a)))
      ((Real.exp (c * (z.1 - a)) * c) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
    convert ((((hasFDerivAt_fst (p := z)).sub_const a).const_mul c).exp) using 1
    ext <;> simp [mul_comm, mul_left_comm]
  have hd := hw.smul hξ.hasFDerivAt
  rw [Pi.smul_def'] at hd
  rw [jet_apply, hd.fderiv, jetWeightShear_apply, jet_apply]
  ext <;> simp [ContinuousLinearMap.smulRight_apply, smul_smul]
  module

/-- Removing an exponential weight uses the inverse shear on the actual jet. -/
theorem exp_weight_jet (c a : ℝ) {ξ : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hξ : DifferentiableAt ℝ ξ z) :
    Real.exp (c * (z.1 - a)) • jet ξ z =
      jetWeightShear (-c) (jet (fun q : ℝ × ℝ ↦ Real.exp (c * (q.1 - a)) • ξ q) z) := by
  rw [jet_exp_weight c a hξ, jetWeightShear_neg_apply]

/-- The jet of the weighted section is bounded by the weighted jet, uniformly in its origin.
-/
theorem norm_jet_exp_weight_le (c a : ℝ) {ξ : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hξ : DifferentiableAt ℝ ξ z) :
    ‖jet (fun q : ℝ × ℝ ↦ Real.exp (c * (q.1 - a)) • ξ q) z‖ ≤
      (1 + |c|) * ‖Real.exp (c * (z.1 - a)) • jet ξ z‖ := by
  rw [jet_exp_weight c a hξ]
  simpa only [jetWeightShear_apply] using
    norm_shearedJet_le c (Real.exp (c * (z.1 - a)) • jet ξ z)

/-- The weighted jet is bounded by the jet of the weighted section, with the same constant.
-/
theorem norm_exp_weight_jet_le (c a : ℝ) {ξ : ℝ × ℝ → V} {z : ℝ × ℝ}
    (hξ : DifferentiableAt ℝ ξ z) :
    ‖Real.exp (c * (z.1 - a)) • jet ξ z‖ ≤
      (1 + |c|) * ‖jet (fun q : ℝ × ℝ ↦ Real.exp (c * (q.1 - a)) • ξ q) z‖ := by
  calc
    _ = ‖jetWeightShear (-c)
        (jet (fun q : ℝ × ℝ ↦ Real.exp (c * (q.1 - a)) • ξ q) z)‖ :=
      congrArg norm (exp_weight_jet c a hξ)
    _ ≤ _ := by
      simpa only [jetWeightShear_apply, abs_neg] using norm_shearedJet_le (-c)
        (jet (fun q : ℝ × ℝ ↦ Real.exp (c * (q.1 - a)) • ξ q) z)

/-- Conjugation by an exponential changes the complete quasilinear jet coefficient by
the expected zeroth-order term. This does not discard the weight derivative. -/
theorem quasilinearJetCoefficient_comp_weightShear
    (a : V →L[ℝ] V) (da : V →L[ℝ] V →L[ℝ] V) (dg : V →L[ℝ] V) (b : V) (c : ℝ) :
    (quasilinearJetCoefficient a da dg b).comp (jetWeightShear (-c)) =
      quasilinearJetCoefficient a da dg b - c • ContinuousLinearMap.fst ℝ V (V × V) := by
  apply ContinuousLinearMap.ext
  intro q
  simp only [ContinuousLinearMap.comp_apply, jetWeightShear_apply,
    quasilinearJetCoefficient_apply, sub_apply, smul_apply,
    ContinuousLinearMap.coe_fst', neg_smul]
  abel

/-- Weighted-jet membership and the jet of the weighted section give the same `Lᵖ`
condition. This holds on every measurable observation region and for every exponent. -/
theorem memLp_jet_exp_weight_iff (c a : ℝ) (p : ℝ≥0∞) (μ : Measure (ℝ × ℝ))
    {ξ : ℝ × ℝ → V} (hξ : Differentiable ℝ ξ) :
    MemLp (jet (fun q : ℝ × ℝ ↦ Real.exp (c * (q.1 - a)) • ξ q)) p μ ↔
      MemLp (fun q : ℝ × ℝ ↦ Real.exp (c * (q.1 - a)) • jet ξ q) p μ := by
  constructor
  · intro h
    exact (h.continuousLinearMap_comp (jetWeightShear (-c))).ae_eq
      (ae_of_all _ fun z ↦ (exp_weight_jet c a (hξ z)).symm)
  · intro h
    exact (h.continuousLinearMap_comp (jetWeightShear c)).ae_eq
      (ae_of_all _ fun z ↦ (jet_exp_weight c a (hξ z)).symm)

/-- Quantitative norm transfer from the weighted jet to the jet of the weighted section.
The estimate holds on every observation measure, including restricted end tails. -/
theorem eLpNorm_jet_exp_weight_le (c a : ℝ) (p : ℝ≥0∞) (μ : Measure (ℝ × ℝ))
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 1 ξ) :
    eLpNorm (jet (fun q : ℝ × ℝ ↦ Real.exp (c * (q.1 - a)) • ξ q)) p μ ≤
      (1 + ‖c‖₊) • eLpNorm (fun q : ℝ × ℝ ↦ Real.exp (c * (q.1 - a)) • jet ξ q) p μ := by
  have hw : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ Real.exp (c * (q.1 - a))) := by fun_prop
  have hc : ContDiff ℝ 1 (fun q : ℝ × ℝ ↦ Real.exp (c * (q.1 - a)) • ξ q) := by
    simpa only [Pi.smul_def'] using hw.smul hξ
  apply eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    (continuous_jet hc).aestronglyMeasurable (ae_of_all _ fun z ↦ ?_) p
  apply NNReal.coe_le_coe.mp
  simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, coe_nnNorm,
    Real.norm_eq_abs] using norm_jet_exp_weight_le c a (hξ.differentiable one_ne_zero z)

/-- Quantitative norm transfer in the reverse direction, with the same origin-independent
constant. The two estimates prove equivalence of the actual first-order norm readings. -/
theorem eLpNorm_exp_weight_jet_le (c a : ℝ) (p : ℝ≥0∞) (μ : Measure (ℝ × ℝ))
    {ξ : ℝ × ℝ → V} (hξ : ContDiff ℝ 1 ξ) :
    eLpNorm (fun q : ℝ × ℝ ↦ Real.exp (c * (q.1 - a)) • jet ξ q) p μ ≤
      (1 + ‖c‖₊) • eLpNorm (jet (fun q : ℝ × ℝ ↦ Real.exp (c * (q.1 - a)) • ξ q)) p μ := by
  have hw : Continuous (fun q : ℝ × ℝ ↦ Real.exp (c * (q.1 - a))) := by fun_prop
  have hc : Continuous (fun q : ℝ × ℝ ↦ Real.exp (c * (q.1 - a)) • jet ξ q) := by
    simpa only [Pi.smul_def'] using hw.smul (continuous_jet hξ)
  apply eLpNorm_le_nnreal_smul_eLpNorm_of_ae_le_mul
    hc.aestronglyMeasurable (ae_of_all _ fun z ↦ ?_) p
  apply NNReal.coe_le_coe.mp
  simpa only [NNReal.coe_mul, NNReal.coe_add, NNReal.coe_one, coe_nnNorm,
    Real.norm_eq_abs] using norm_exp_weight_jet_le c a (hξ.differentiable one_ne_zero z)

/-- The pinned growing multiplier changes under translation by at most the displayed
exponential factor. The factor depends on the translation length and is not suppressed. -/
theorem pinnedEndMultiplier_add_le {δ : ℝ} (hδ : 0 ≤ δ) (a : ℝ) (z : ℝ × ℝ) :
    Floer.V4.sobolevEndMultiplier δ (z + (a, 0)) ≤
      Real.exp (δ * |a|) * Floer.V4.sobolevEndMultiplier δ z := by
  unfold Floer.V4.sobolevEndMultiplier
  rw [← Real.exp_add]
  apply Real.exp_le_exp.mpr
  have h := mul_le_mul_of_nonneg_left (abs_add_le z.1 a) hδ
  change δ * |z.1 + a| ≤ _
  nlinarith

/-- The reverse translation bound uses the same factor. Together the two bounds give
the exact uniformity available for comparison of the pinned weights. -/
theorem pinnedEndMultiplier_le_add {δ : ℝ} (hδ : 0 ≤ δ) (a : ℝ) (z : ℝ × ℝ) :
    Floer.V4.sobolevEndMultiplier δ z ≤
      Real.exp (δ * |a|) * Floer.V4.sobolevEndMultiplier δ (z + (a, 0)) := by
  have h := pinnedEndMultiplier_add_le hδ (-a) (z + (a, 0))
  have hz : (z + (a, 0)) + (-a, 0) = z := by ext <;> simp
  simpa only [abs_neg, hz] using h

/-- On a positive tail the pinned multiplier is the positive signed exponential. -/
theorem pinnedEndMultiplier_of_nonneg (δ : ℝ) {z : ℝ × ℝ} (hz : 0 ≤ z.1) :
    Floer.V4.sobolevEndMultiplier δ z = Real.exp (δ * z.1) := by
  simp only [Floer.V4.sobolevEndMultiplier, abs_of_nonneg hz]

/-- On a negative tail the pinned multiplier is the negative signed exponential. -/
theorem pinnedEndMultiplier_of_nonpos (δ : ℝ) {z : ℝ × ℝ} (hz : z.1 ≤ 0) :
    Floer.V4.sobolevEndMultiplier δ z = Real.exp (-δ * z.1) := by
  simp only [Floer.V4.sobolevEndMultiplier, abs_of_nonpos hz, mul_neg, neg_mul]

/-- On a positive end, the prescribed growing weight on the classical jet is integrable
exactly when the jet in the positive exponential gauge is integrable. -/
theorem memLp_pinned_weight_jet_positive_iff (δ : ℝ) (p : ℝ≥0∞)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (hpos : ∀ z ∈ S, 0 ≤ z.1)
    {ξ : ℝ × ℝ → V} (hξ : Differentiable ℝ ξ) :
    MemLp (fun z ↦ Floer.V4.sobolevEndMultiplier δ z • jet ξ z) p (volume.restrict S) ↔
      MemLp (jet (fun z : ℝ × ℝ ↦ Real.exp (δ * z.1) • ξ z)) p (volume.restrict S) := by
  have heq : (fun z ↦ Floer.V4.sobolevEndMultiplier δ z • jet ξ z) =ᵐ[volume.restrict S]
      (fun z ↦ Real.exp (δ * z.1) • jet ξ z) := by
    filter_upwards [self_mem_ae_restrict hS] with z hz
    rw [pinnedEndMultiplier_of_nonneg δ (hpos z hz)]
  rw [memLp_congr_ae heq]
  simpa only [sub_zero] using (memLp_jet_exp_weight_iff δ 0 p (volume.restrict S) hξ).symm

/-- On a negative end the same prescribed growing weight uses the negative exponential
gauge. There is no change of the positive chordwise weight itself. -/
theorem memLp_pinned_weight_jet_negative_iff (δ : ℝ) (p : ℝ≥0∞)
    {S : Set (ℝ × ℝ)} (hS : MeasurableSet S) (hneg : ∀ z ∈ S, z.1 ≤ 0)
    {ξ : ℝ × ℝ → V} (hξ : Differentiable ℝ ξ) :
    MemLp (fun z ↦ Floer.V4.sobolevEndMultiplier δ z • jet ξ z) p (volume.restrict S) ↔
      MemLp (jet (fun z : ℝ × ℝ ↦ Real.exp (-δ * z.1) • ξ z)) p (volume.restrict S) := by
  have heq : (fun z ↦ Floer.V4.sobolevEndMultiplier δ z • jet ξ z) =ᵐ[volume.restrict S]
      (fun z ↦ Real.exp (-δ * z.1) • jet ξ z) := by
    filter_upwards [self_mem_ae_restrict hS] with z hz
    rw [pinnedEndMultiplier_of_nonpos δ (hneg z hz)]
  rw [memLp_congr_ae heq]
  simpa only [sub_zero] using (memLp_jet_exp_weight_iff (-δ) 0 p (volume.restrict S) hξ).symm

end JainFirst.StripGluing
