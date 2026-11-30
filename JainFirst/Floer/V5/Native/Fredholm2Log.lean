module

public import JainFirst.CornerCapWeightedHalfDisc
public import TauCeti.LinearAlgebra.Complex.Determinant
public import Mathlib.MeasureTheory.Function.Jacobian
public import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
public import Mathlib.MeasureTheory.Measure.Lebesgue.Complex
public import TauCeti.MeasureTheory.Function.Lp.CompMeasurePreservingEquiv
import all JainFirst.CornerCapWeightedHalfDisc

/-!
# Logarithmic corner coordinates with the area Jacobian

The complex exponential identifies the closed left half-strip with the closed
upper half-disc minus its corner. The Jacobian is proved and the omitted point
is removed only by its zero area. This gives the actual pushforward identity
for area measure, rather than a formal radial-exponent calculation.

The fourth-power radial weight cancels the Jacobian exactly. Classical jets and
the two real edge traces are computed in the same coordinates. Completion and
surjectivity statements for a weighted half-disc boundary domain are separate.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Real Set
open scoped ENNReal NNReal Topology

namespace JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- The closed left half-strip used for holomorphic logarithmic coordinates. -/
def cornerHalfStrip : Set ℂ := {w | w.re ≤ 0 ∧ w.im ∈ Icc (0 : ℝ) 1}

/-- The exponential map from the left half-strip to the upper half-disc. -/
def cornerExp (w : ℂ) : ℂ := Complex.exp ((π : ℂ) * w)

/-- The principal logarithmic inverse, including both radial edges. -/
def cornerLog (z : ℂ) : ℂ := Complex.log z / (π : ℂ)

private theorem measurableSet_cornerHalfStrip : MeasurableSet cornerHalfStrip := by
  exact (isClosed_le continuous_re continuous_const).measurableSet.inter
    (measurableSet_Icc.preimage continuous_im.measurable)

private theorem cornerExp_ne_zero (w : ℂ) : cornerExp w ≠ 0 := Complex.exp_ne_zero _

/-- Logarithm is a genuine left inverse on the entire closed half-strip. -/
theorem cornerLog_cornerExp {w : ℂ} (hw : w ∈ cornerHalfStrip) :
    cornerLog (cornerExp w) = w := by
  have hlow : -π < ((π : ℂ) * w).im := by
    simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    nlinarith [hw.2.1, Real.pi_pos]
  have hhigh : ((π : ℂ) * w).im ≤ π := by
    simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero]
    nlinarith [hw.2.2, Real.pi_pos]
  rw [cornerLog, cornerExp, Complex.log_exp hlow hhigh]
  field_simp

/-- Exponentiation is a right inverse at every nonzero half-disc point. -/
theorem cornerExp_cornerLog {z : ℂ} (hz : z ≠ 0) : cornerExp (cornerLog z) = z := by
  unfold cornerExp cornerLog
  rw [show (π : ℂ) * (Complex.log z / (π : ℂ)) = Complex.log z by field_simp,
    Complex.exp_log hz]

/-- The actual image is the closed half-disc with just its puncture removed. -/
theorem image_cornerExp : cornerExp '' cornerHalfStrip = CornerCap.halfDisc \ {0} := by
  ext z
  constructor
  · rintro ⟨w, hw, rfl⟩
    refine ⟨⟨?_, ?_⟩, cornerExp_ne_zero w⟩
    · rw [mem_closedBall_zero_iff, cornerExp, Complex.norm_exp]
      apply Real.exp_le_one_iff.2
      simpa using mul_nonpos_of_nonneg_of_nonpos Real.pi_pos.le hw.1
    · change 0 ≤ (Complex.exp ((π : ℂ) * w)).im
      rw [Complex.exp_im]
      apply mul_nonneg (Real.exp_pos _).le
      apply Real.sin_nonneg_of_mem_Icc
      constructor <;>
        simp only [mul_im, ofReal_re, ofReal_im, zero_mul, add_zero] <;>
        nlinarith [hw.2.1, hw.2.2, Real.pi_pos]
  · rintro ⟨hz, hzero⟩
    refine ⟨cornerLog z, ?_, cornerExp_cornerLog hzero⟩
    have hn : ‖z‖ ≤ 1 := mem_closedBall_zero_iff.1 hz.1
    have harg : 0 ≤ z.arg := Complex.arg_nonneg_iff.2 hz.2
    change (Complex.log z / (π : ℂ)).re ≤ 0 ∧
      (Complex.log z / (π : ℂ)).im ∈ Icc (0 : ℝ) 1
    rw [Complex.div_ofReal_re, Complex.div_ofReal_im, Complex.log_re, Complex.log_im]
    exact ⟨div_nonpos_of_nonpos_of_nonneg (Real.log_nonpos (norm_nonneg _) hn)
      Real.pi_pos.le, div_nonneg harg Real.pi_pos.le,
      (div_le_one Real.pi_pos).2 (Complex.arg_le_pi z)⟩

private def cornerExpDerivative (w : ℂ) : ℂ →L[ℝ] ℂ :=
  (((π : ℂ) * cornerExp w) • ContinuousLinearMap.id ℂ ℂ).restrictScalars ℝ

private theorem hasFDerivAt_cornerExp (w : ℂ) :
    HasFDerivAt cornerExp (cornerExpDerivative w) w := by
  have hc : HasDerivAt cornerExp ((π : ℂ) * cornerExp w) w := by
    change HasDerivAt (fun z : ℂ ↦ Complex.exp ((π : ℂ) * z))
      ((π : ℂ) * Complex.exp ((π : ℂ) * w)) w
    simpa only [Function.comp_def, mul_one, mul_comm] using
      (Complex.hasDerivAt_exp ((π : ℂ) * w)).comp w
        ((hasDerivAt_id w).const_mul (π : ℂ))
  have he : cornerExpDerivative w =
      (ContinuousLinearMap.toSpanSingleton ℂ ((π : ℂ) * cornerExp w)).restrictScalars ℝ := by
    ext v
    simp [cornerExpDerivative, smul_eq_mul, mul_comm]
  rw [he]
  exact hc.hasFDerivAt.restrictScalars ℝ

/-- The real area Jacobian of the logarithmic corner coordinate. -/
def cornerJacobian (w : ℂ) : ℝ := π ^ 2 * Real.exp (2 * π * w.re)

private theorem det_cornerExpDerivative (w : ℂ) :
    (cornerExpDerivative w).det = cornerJacobian w := by
  rw [ContinuousLinearMap.det]
  change ((((π : ℂ) * cornerExp w) • LinearMap.id).restrictScalars ℝ).det = _
  rw [LinearMap.det_restrictScalars_eq_normSq, LinearMap.det_smul, LinearMap.det_id]
  simp only [Module.finrank_self, pow_one, mul_one, Complex.normSq_eq_norm_sq,
    norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    cornerExp, Complex.norm_exp, Complex.mul_re, Complex.ofReal_re,
    Complex.ofReal_im, zero_mul, sub_zero, mul_pow]
  rw [← Real.exp_nat_mul]
  congr 2; ring

/-- The Jacobian-weighted half-strip measure in logarithmic coordinates. -/
def cornerStripMeasure : Measure ℂ :=
  (volume.restrict cornerHalfStrip).withDensity fun w ↦ ENNReal.ofReal (cornerJacobian w)

/-- The logarithmic chart pushes its explicit Jacobian measure onto half-disc area measure. -/
theorem map_cornerExp_measure :
    Measure.map cornerExp cornerStripMeasure = CornerCap.halfDiscMeasure := by
  have hinj : InjOn cornerExp cornerHalfStrip := by
    intro x hx y hy h
    simpa only [cornerLog_cornerExp hx, cornerLog_cornerExp hy] using congrArg cornerLog h
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (μ := (volume : Measure ℂ))
    measurableSet_cornerHalfStrip.nullMeasurableSet
    (fun w _ ↦ (hasFDerivAt_cornerExp w).hasFDerivWithinAt) hinj
  have hJ (w : ℂ) : 0 ≤ cornerJacobian w := by unfold cornerJacobian; positivity
  simp only [det_cornerExpDerivative, abs_of_nonneg (hJ _)] at h
  rw [image_cornerExp] at h
  refine h.trans (Measure.restrict_congr_set ?_)
  filter_upwards [(volume : Measure ℂ).ae_ne 0] with z hz
  simp only [Set.mem_sdiff, mem_singleton_iff, hz, not_false_eq_true, and_true]

/-- The exponential is measure preserving for the constructed Jacobian measure. -/
theorem measurePreserving_cornerExp :
    MeasurePreserving cornerExp cornerStripMeasure CornerCap.halfDiscMeasure :=
  ⟨(by unfold cornerExp; fun_prop), map_cornerExp_measure⟩

private theorem ae_cornerLog_cornerExp : cornerLog ∘ cornerExp =ᵐ[cornerStripMeasure] id := by
  have hmem : ∀ᵐ w ∂cornerStripMeasure, w ∈ cornerHalfStrip :=
    (withDensity_absolutelyContinuous _ _).ae_le
      (ae_restrict_mem measurableSet_cornerHalfStrip)
  exact hmem.mono fun w hw ↦ cornerLog_cornerExp hw

private theorem ae_cornerExp_cornerLog :
    cornerExp ∘ cornerLog =ᵐ[CornerCap.halfDiscMeasure] id := by
  filter_upwards [ae_restrict_of_ae ((volume : Measure ℂ).ae_ne 0)] with z hz
  exact cornerExp_cornerLog hz

/-- The principal logarithm pushes half-disc area back to the Jacobian measure. -/
theorem measurePreserving_cornerLog :
    MeasurePreserving cornerLog CornerCap.halfDiscMeasure cornerStripMeasure := by
  have hexp : Measurable cornerExp := by unfold cornerExp; fun_prop
  have hlog : Measurable cornerLog := by unfold cornerLog; fun_prop
  refine ⟨hlog, ?_⟩
  rw [← map_cornerExp_measure, Measure.map_map hlog hexp,
    Measure.map_congr ae_cornerLog_cornerExp, Measure.map_id]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  (p : ℝ≥0∞) [Fact (1 ≤ p)]

/-- The actual logarithmic `Lᵖ` change of variables is an isometric equivalence,
with inverse given by the principal logarithm. The Jacobian measure is explicit. -/
def cornerLpEquiv : Lp V p CornerCap.halfDiscMeasure ≃ₗᵢ[ℝ] Lp V p cornerStripMeasure :=
  Lp.compMeasurePreservingₗᵢEquiv ℝ measurePreserving_cornerExp
    measurePreserving_cornerLog ae_cornerExp_cornerLog

/-- The logarithmic equivalence acts by the displayed exponential map almost everywhere. -/
theorem cornerLpEquiv_ae (f : Lp V p CornerCap.halfDiscMeasure) :
    cornerLpEquiv p f =ᵐ[cornerStripMeasure] fun w ↦ f (cornerExp w) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv ℝ measurePreserving_cornerExp
    measurePreserving_cornerLog ae_cornerExp_cornerLog f

/-- The inverse logarithmic equivalence has the displayed principal-logarithm action. -/
theorem cornerLpEquiv_symm_ae (f : Lp V p cornerStripMeasure) :
    (cornerLpEquiv p).symm f =ᵐ[CornerCap.halfDiscMeasure] fun z ↦ f (cornerLog z) :=
  Lp.coeFn_compMeasurePreservingₗᵢEquiv_symm ℝ measurePreserving_cornerExp
    measurePreserving_cornerLog ae_cornerExp_cornerLog f

/-- The fourth-power radial weight cancels precisely the logarithmic area Jacobian. -/
theorem capWeight_four_jacobian (δ : ℝ) (w : ℂ) :
    (CornerCap.radialWeight (CornerCap.capWeightExponent δ 4) (cornerExp w)) ^ 4 *
      cornerJacobian w = π ^ 2 * Real.exp (-4 * δ * w.re) := by
  simp only [CornerCap.radialWeight, cornerExp, Complex.norm_exp, Complex.mul_re,
    Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, Real.log_exp,
    CornerCap.capWeightExponent, NNReal.coe_ofNat, cornerJacobian]
  rw [← Real.exp_nat_mul]
  rw [mul_left_comm, ← Real.exp_add]
  congr 2
  field_simp
  ring

/-- The cylindrical half-disc jet becomes the ordinary jet in the two logarithmic directions. -/
theorem cylindricalJet_cornerExp {ξ : ℂ → V} {w : ℂ}
    (hξ : DifferentiableAt ℝ ξ (cornerExp w)) :
    (ξ (cornerExp w), fderiv ℝ (ξ ∘ cornerExp) w 1,
      fderiv ℝ (ξ ∘ cornerExp) w Complex.I) =
        CornerCap.cylindricalJet ξ (cornerExp w) := by
  have hd := (hξ.hasFDerivAt.comp w (hasFDerivAt_cornerExp w)).fderiv
  rw [hd]
  simp [cornerExpDerivative, CornerCap.cylindricalJet, Complex.real_smul,
    mul_comm, mul_left_comm]

/-- Smooth half-disc radial traces become the two genuine logarithmic strip-edge traces. -/
theorem halfDiscTest_log_traces (F₀ F₁ : Submodule ℝ V) (Λ : Circle → Submodule ℝ V)
    (ξ : CornerCap.halfDiscTest F₀ F₁ Λ) {s : ℝ} (hs : s < 0) :
    (ξ : ℂ → V) (cornerExp (s : ℂ)) ∈ F₀ ∧
      (ξ : ℂ → V) (cornerExp ((s : ℂ) + Complex.I)) ∈ F₁ := by
  obtain ⟨_, _, h₀, h₁, _⟩ := ξ.2
  have hr : Real.exp (π * s) ∈ Ioo (0 : ℝ) 1 :=
    ⟨Real.exp_pos _, Real.exp_lt_one_iff.2 (mul_neg_of_pos_of_neg Real.pi_pos hs)⟩
  have hbottom : cornerExp (s : ℂ) = (Real.exp (π * s) : ℂ) := by
    simp [cornerExp, ← Complex.ofReal_mul, Complex.ofReal_exp]
  have htop : cornerExp ((s : ℂ) + Complex.I) = -(Real.exp (π * s) : ℂ) := by
    rw [cornerExp, mul_add, Complex.exp_add, Complex.exp_pi_mul_I]
    simp [← Complex.ofReal_mul, Complex.ofReal_exp]
  rw [hbottom, htop]
  exact ⟨h₀ _ hr, h₁ _ hr⟩

/-- The exact fourth-power weighted norm identity, including its area factor.
The functions need not already have finite norm. -/
theorem integral_capWeight_four (δ : ℝ) (f : ℂ → V) :
    (∫ z, ‖CornerCap.radialWeight (CornerCap.capWeightExponent δ 4) z • f z‖ ^ 4
      ∂CornerCap.halfDiscMeasure) =
        π ^ 2 * ∫ w in cornerHalfStrip, ‖Real.exp (-δ * w.re) • f (cornerExp w)‖ ^ 4 := by
  have hinj : InjOn cornerExp cornerHalfStrip := by
    intro x hx y hy h
    simpa only [cornerLog_cornerExp hx, cornerLog_cornerExp hy] using congrArg cornerLog h
  have h := integral_image_eq_integral_abs_det_fderiv_smul (μ := (volume : Measure ℂ))
    measurableSet_cornerHalfStrip
    (fun w _ ↦ (hasFDerivAt_cornerExp w).hasFDerivWithinAt) hinj
    (fun z ↦ ‖CornerCap.radialWeight (CornerCap.capWeightExponent δ 4) z • f z‖ ^ 4)
  have heq : volume.restrict (cornerExp '' cornerHalfStrip) = CornerCap.halfDiscMeasure := by
    rw [image_cornerExp]
    apply Measure.restrict_congr_set
    filter_upwards [(volume : Measure ℂ).ae_ne 0] with z hz
    simp only [Set.mem_sdiff, mem_singleton_iff, hz, not_false_eq_true, and_true]
  change (∫ z, _ ∂volume.restrict (cornerExp '' cornerHalfStrip)) = _ at h
  rw [heq] at h
  rw [h, ← integral_const_mul]
  apply setIntegral_congr_fun measurableSet_cornerHalfStrip
  intro w _
  have hJ : 0 ≤ cornerJacobian w := by unfold cornerJacobian; positivity
  have hr : 0 < CornerCap.radialWeight (CornerCap.capWeightExponent δ 4) (cornerExp w) :=
    Real.exp_pos _
  simp only [det_cornerExpDerivative, abs_of_nonneg hJ, smul_eq_mul, norm_smul,
    Real.norm_eq_abs, abs_of_pos hr, abs_of_pos (Real.exp_pos _), mul_pow]
  have he : Real.exp (-δ * w.re) ^ 4 = Real.exp (-4 * δ * w.re) := by
    rw [← Real.exp_nat_mul]
    congr 1
    ring
  rw [he]
  calc
    _ = (CornerCap.radialWeight (CornerCap.capWeightExponent δ 4) (cornerExp w) ^ 4 *
        cornerJacobian w) * ‖f (cornerExp w)‖ ^ 4 := by ring
    _ = _ := by rw [capWeight_four_jacobian]; ring

end JainFirst.Floer.V5.Native
