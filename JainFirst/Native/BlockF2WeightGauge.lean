module

public import JainFirst.Native.BlockF2Operator
import all JainFirst.Native.BlockF2Operator
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.V5.Native.Fredholm2Weights
import all JainFirst.Native.FredholmWeightedOperators
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# A smooth weight gauge on the native two-ended strip completion

The norm uses `exp (δ * |s|)` on the three raw slots. A smooth weight with exponent
`δ * sqrt (s² + 1)` is comparable to it. Multiplication by the smooth weight changes
the completion parameter while retaining arbitrary moving boundary planes. On the
actual corner CR operator the transported correction is the longitudinal logarithmic
derivative, whose absolute value is bounded by `|δ|`.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Topology

namespace JainFirst.Native.Slice.Block

open NativeInterface.V2 JainFirst.Floer.V5.Native

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 100000

private abbrev Point := ℝ × ℝ
local notation "μ" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

private def smoothHeight (s : ℝ) : ℝ := Real.sqrt (s ^ 2 + 1)

private theorem smoothHeight_pos (s : ℝ) : 0 < smoothHeight s :=
  Real.sqrt_pos.2 (by positivity)

private theorem smoothHeight_sq (s : ℝ) : smoothHeight s ^ 2 = s ^ 2 + 1 :=
  Real.sq_sqrt (by positivity)

private theorem abs_le_smoothHeight (s : ℝ) : |s| ≤ smoothHeight s := by
  apply (sq_le_sq₀ (abs_nonneg _) (smoothHeight_pos s).le).mp
  rw [sq_abs, smoothHeight_sq]
  linarith

private theorem smoothHeight_le_abs_add_one (s : ℝ) : smoothHeight s ≤ |s| + 1 := by
  apply (sq_le_sq₀ (smoothHeight_pos s).le (by positivity : 0 ≤ |s| + 1)).mp
  rw [smoothHeight_sq, add_sq, sq_abs]
  nlinarith [abs_nonneg s]

private theorem contDiff_smoothHeight : ContDiff ℝ ∞ smoothHeight := by
  unfold smoothHeight
  exact ((contDiff_id.pow 2).add contDiff_const).sqrt (fun s ↦ by positivity)

/-- Logarithmic derivative of `s ↦ exp (η * sqrt (s² + 1))`. -/
def stripWeightLogDerivative (η s : ℝ) : ℝ := η * (s / smoothHeight s)

theorem abs_stripWeightLogDerivative_le (η s : ℝ) : |stripWeightLogDerivative η s| ≤ |η| := by
  rw [stripWeightLogDerivative, abs_mul, abs_div, abs_of_pos (smoothHeight_pos s)]
  exact mul_le_of_le_one_right (abs_nonneg _) ((div_le_one (smoothHeight_pos s)).2
    (abs_le_smoothHeight s))

private theorem continuous_stripWeightLogDerivative (η : ℝ) :
    Continuous (stripWeightLogDerivative η) :=
  continuous_const.mul (continuous_id.div contDiff_smoothHeight.continuous
    (fun s ↦ (smoothHeight_pos s).ne'))

private theorem hasDerivAt_smoothHeight (s : ℝ) :
    HasDerivAt smoothHeight (s / smoothHeight s) s := by
  have h : HasDerivAt (fun x : ℝ ↦ x ^ 2 + 1) (2 * s) s := by
    simpa using (((hasDerivAt_id s).pow 2).add_const 1)
  convert h.sqrt (by positivity : s ^ 2 + 1 ≠ 0) using 1
  · unfold smoothHeight
    rfl
  · change _ = _ / (2 * smoothHeight s)
    field_simp

private def smoothWeight (η : ℝ) (z : Point) : ℝ := Real.exp (η * smoothHeight z.1)

private theorem contDiff_smoothWeight (η : ℝ) : ContDiff ℝ ∞ (smoothWeight η) :=
  Real.contDiff_exp.comp (contDiff_const.mul (contDiff_smoothHeight.comp contDiff_fst))

private theorem hasFDerivAt_smoothWeight (η : ℝ) (z : Point) :
    HasFDerivAt (smoothWeight η)
      ((smoothWeight η z * stripWeightLogDerivative η z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z := by
  exact (((hasDerivAt_smoothHeight z.1).const_mul η).exp).comp_hasFDerivAt z
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt

private def weightRatio (η : ℝ) (z : Point) : ℝ :=
  Real.exp (η * (smoothHeight z.1 - |z.1|))

private theorem continuous_weightRatio (η : ℝ) : Continuous (weightRatio η) :=
  Real.continuous_exp.comp (continuous_const.mul
    ((contDiff_smoothHeight.continuous.comp continuous_fst).sub continuous_fst.abs))

private theorem weightRatio_pos (η : ℝ) (z : Point) : 0 < weightRatio η z := Real.exp_pos _

private theorem weightRatio_le (η : ℝ) (z : Point) : weightRatio η z ≤ Real.exp |η| := by
  have h := abs_le_smoothHeight z.1
  have h' := smoothHeight_le_abs_add_one z.1
  apply Real.exp_le_exp.2
  calc η * (smoothHeight z.1 - |z.1|) ≤ |η * (smoothHeight z.1 - |z.1|)| := le_abs_self _
    _ = |η| * (smoothHeight z.1 - |z.1|) := by rw [abs_mul, abs_of_nonneg (sub_nonneg.2 h)]
    _ ≤ |η| := mul_le_of_le_one_right (abs_nonneg _) (by linarith)

private theorem weightRatio_inverse (η : ℝ) (z : Point) :
    weightRatio (-η) z * weightRatio η z = 1 := by
  rw [weightRatio, weightRatio, ← Real.exp_add, neg_mul, neg_add_cancel, Real.exp_zero]

private theorem weightRatio_mul (δ₁ δ₂ : ℝ) (z : Point) :
    weightRatio (δ₁ - δ₂) z * Real.exp (δ₁ * |z.1|) =
      Real.exp (δ₂ * |z.1|) * smoothWeight (δ₁ - δ₂) z := by
  unfold weightRatio smoothWeight
  rw [← Real.exp_add, ← Real.exp_add]
  congr 1
  ring

section Domain

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private abbrev Triple (V : Type*) := V × V × V

private theorem continuous_weightJet : Continuous (weightJet (V := V)) := by
  have heq : weightJet (V := V) = fun b ↦ ContinuousLinearMap.id ℝ (Triple V) +
      b • longitudinalSlot.comp (ContinuousLinearMap.fst ℝ V (V × V)) := by
    funext b
    apply ContinuousLinearMap.ext
    intro x
    exact Prod.ext (by simp [weightJet, longitudinalSlot])
      (Prod.ext (by simp [weightJet, longitudinalSlot]) (by simp [weightJet, longitudinalSlot]))
  rw [heq]
  fun_prop

private def weightGaugeField (η : ℝ) (z : Point) : Triple V →L[ℝ] Triple V :=
  weightRatio η z • weightJet (stripWeightLogDerivative η z.1)

private theorem weightGaugeField_memLp (η : ℝ) :
    MemLp (weightGaugeField (V := V) η) ∞ μ := by
  have hc : Continuous (weightGaugeField (V := V) η) :=
    (continuous_weightRatio η).smul (continuous_weightJet.comp
      ((continuous_stripWeightLogDerivative η).comp continuous_fst))
  refine memLp_top_of_bound hc.aestronglyMeasurable
    (Real.exp |η| * (1 + |η|)) (ae_of_all _ fun z ↦ ?_)
  have hshear : ‖weightJet (V := V) (stripWeightLogDerivative η z.1)‖ ≤ 1 + |η| := by
    refine ContinuousLinearMap.opNorm_le_bound _ (by positivity) fun x ↦ ?_
    exact (norm_weightJet_le _ x).trans (mul_le_mul_of_nonneg_right
      (add_le_add le_rfl (abs_stripWeightLogDerivative_le η z.1)) (norm_nonneg _))
  rw [weightGaugeField, norm_smul, Real.norm_eq_abs, abs_of_pos (weightRatio_pos η z)]
  exact mul_le_mul (weightRatio_le η z) hshear (norm_nonneg _) (Real.exp_pos _).le

private theorem weightGaugeField_inverse (η : ℝ) (z : Point) (x : Triple V) :
    weightGaugeField (-η) z (weightGaugeField η z x) = x := by
  simp only [weightGaugeField, smul_apply, map_smul, smul_smul,
    stripWeightLogDerivative, neg_mul, weightJet_inverse]
  rw [mul_comm, weightRatio_inverse, one_smul]

private def weightGaugeRaw (η : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp (Triple V) p μ →L[ℝ] Lp (Triple V) p μ :=
  Lp.operatorMultiplication p ((weightGaugeField_memLp η).toLp (weightGaugeField η))

private theorem weightGaugeRaw_ae (η : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : Lp (Triple V) p μ) : weightGaugeRaw η p x =ᵐ[μ] fun z ↦ weightGaugeField η z (x z) := by
  let a := (weightGaugeField_memLp (V := V) η).toLp (weightGaugeField η)
  filter_upwards [Lp.operatorMultiplication_ae a x,
    (weightGaugeField_memLp (V := V) η).coeFn_toLp] with z h₁ h₂
  change Lp.operatorMultiplication p a x z = _
  rw [h₁, h₂]

private theorem weightGaugeRaw_inverse (η : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : Lp (Triple V) p μ) : weightGaugeRaw (-η) p (weightGaugeRaw η p x) = x := by
  apply Lp.ext
  filter_upwards [weightGaugeRaw_ae (-η) p (weightGaugeRaw η p x), weightGaugeRaw_ae η p x]
    with z h₁ h₂
  rw [h₁, h₂, weightGaugeField_inverse]

private theorem stripJet_smoothWeight {ξ : Point → V} (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (δ₁ δ₂ : ℝ) {z : Point} (hz : z ∈ Floer.openStrip) :
    weightGaugeField (δ₁ - δ₂) z (stripJet δ₁ ξ z) =
      stripJet δ₂ (fun w ↦ smoothWeight (δ₁ - δ₂) w • ξ w) z := by
  let η := δ₁ - δ₂
  have hΩ : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  have hn : Floer.closedStrip ∈ 𝓝 z := mem_of_superset (hΩ.mem_nhds hz)
    (fun _ h ↦ Ioo_subset_Icc_self h)
  have hξz : DifferentiableAt ℝ ξ z :=
    ((hξ z (Ioo_subset_Icc_self hz)).contDiffAt hn).differentiableAt (by simp)
  have hd := ((hasFDerivAt_smoothWeight η z).smul hξz.hasFDerivAt).fderiv
  have hs : fderiv ℝ (fun w ↦ smoothWeight η w • ξ w) z (1, 0) =
      smoothWeight η z • (fderiv ℝ ξ z (1, 0) + stripWeightLogDerivative η z.1 • ξ z) := by
    change fderiv ℝ (smoothWeight η • ξ) z (1, 0) = _
    rw [hd]
    simp [ContinuousLinearMap.smulRight_apply, smul_add, smul_smul, add_comm]
  have ht : fderiv ℝ (fun w ↦ smoothWeight η w • ξ w) z (0, 1) =
      smoothWeight η z • fderiv ℝ ξ z (0, 1) := by
    change fderiv ℝ (smoothWeight η • ξ) z (0, 1) = _
    rw [hd]
    simp [ContinuousLinearMap.smulRight_apply]
  change weightGaugeField η z (stripJet δ₁ ξ z) =
    stripJet δ₂ (fun w ↦ smoothWeight η w • ξ w) z
  simp only [stripJet, fderivWithin_of_mem_nhds hn, hs, ht]
  rw [weightGaugeField, smul_apply, map_smul, smul_smul, weightRatio_mul, mul_smul]
  rfl

private theorem weightGaugeRaw_mem_core (δ₁ δ₂ : ℝ)
    (planes : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    {x : Lp (Triple V) p μ} (hx : x ∈ stripCore δ₁ planes p) :
    weightGaugeRaw (δ₁ - δ₂) p x ∈ stripCore δ₂ planes p := by
  obtain ⟨ξ, hξ, hc, htrace, hreal⟩ := hx
  have hΩ : IsOpen Floer.openStrip := isOpen_Ioo.preimage continuous_snd
  refine ⟨fun w ↦ smoothWeight (δ₁ - δ₂) w • ξ w,
    (contDiff_smoothWeight _).contDiffOn.smul hξ, hc.smul_left,
    fun s ↦ ⟨(planes false s).smul_mem _ (htrace s).1, (planes true s).smul_mem _ (htrace s).2⟩,
    ?_⟩
  filter_upwards [weightGaugeRaw_ae (δ₁ - δ₂) p x, hreal, ae_restrict_mem hΩ.measurableSet]
    with z h₁ h₂ hz
  rw [h₁, h₂, stripJet_smoothWeight hξ δ₁ δ₂ hz]

private theorem weightGaugeRaw_mem (δ₁ δ₂ : ℝ)
    (planes : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : StripW1p δ₁ planes p) : weightGaugeRaw (δ₁ - δ₂) p x.val ∈ StripW1p δ₂ planes p := by
  let S := (StripW1p δ₂ planes p).comap (weightGaugeRaw (δ₁ - δ₂) p).toLinearMap
  have hS : IsClosed (S : Set (Lp (Triple V) p μ)) :=
    (Submodule.isClosed_topologicalClosure _).preimage (weightGaugeRaw (δ₁ - δ₂) p).continuous
  have hs : Submodule.span ℝ (stripCore δ₁ planes p) ≤ S := by
    apply Submodule.span_le.2
    intro y hy
    exact Submodule.le_topologicalClosure _
      (Submodule.subset_span (weightGaugeRaw_mem_core δ₁ δ₂ planes p hy))
  exact (Submodule.topologicalClosure_minimal _ hs hS) x.property

private def stripWeightGaugeL (δ₁ δ₂ : ℝ) (planes : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : StripW1p δ₁ planes p →L[ℝ] StripW1p δ₂ planes p :=
  ((weightGaugeRaw (δ₁ - δ₂) p).comp (StripW1p δ₁ planes p).subtypeL).codRestrict _
    (weightGaugeRaw_mem δ₁ δ₂ planes p)

private theorem stripWeightGaugeL_inverse (δ₁ δ₂ : ℝ) (planes : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripW1p δ₁ planes p) :
    stripWeightGaugeL δ₂ δ₁ planes p (stripWeightGaugeL δ₁ δ₂ planes p x) = x := by
  apply Subtype.ext
  change weightGaugeRaw (δ₂ - δ₁) p (weightGaugeRaw (δ₁ - δ₂) p x.val) = x.val
  rw [show δ₂ - δ₁ = -(δ₁ - δ₂) from by ring, weightGaugeRaw_inverse]

/-- The literal completed strips with two different weights are equivalent by the
smooth growing or shrinking rescaling, with the original moving planes retained. -/
def stripWeightGauge (δ₁ δ₂ : ℝ) (planes : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : StripW1p δ₁ planes p ≃L[ℝ] StripW1p δ₂ planes p :=
  ContinuousLinearEquiv.equivOfInverse (stripWeightGaugeL δ₁ δ₂ planes p)
    (stripWeightGaugeL δ₂ δ₁ planes p) (stripWeightGaugeL_inverse δ₁ δ₂ planes p)
    (stripWeightGaugeL_inverse δ₂ δ₁ planes p)

/-- The completed gauge acts on the three literal raw jets by weight ratio and the
weighted longitudinal product rule. -/
theorem stripWeightGauge_ae (δ₁ δ₂ : ℝ) (planes : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripW1p δ₁ planes p) :
    (stripWeightGauge δ₁ δ₂ planes p x).val =ᵐ[μ] fun z ↦
      Real.exp ((δ₁ - δ₂) * (Real.sqrt (z.1 ^ 2 + 1) - |z.1|)) •
        ((x.val z).1, (x.val z).2.1 + stripWeightLogDerivative (δ₁ - δ₂) z.1 • (x.val z).1,
          (x.val z).2.2) := by
  filter_upwards [weightGaugeRaw_ae (δ₁ - δ₂) p x.val] with z hz
  exact hz

end Domain

section Target

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem scalarField_memLp (f : Point → ℝ) (hf : Continuous f) (B : ℝ)
    (hB : ∀ z, |f z| ≤ B) :
    MemLp (fun z ↦ f z • ContinuousLinearMap.id ℝ V) ∞ μ := by
  apply memLp_top_of_bound (hf.smul continuous_const).aestronglyMeasurable B
  apply ae_of_all
  intro z
  change ‖f z • ContinuousLinearMap.id ℝ V‖ ≤ B
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) ContinuousLinearMap.norm_id_le).trans (hB z)

private def stripScalarL (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Point → ℝ) (hf : Continuous f) (B : ℝ) (hB : ∀ z, |f z| ≤ B) :
    StripLp (E := V) p →L[ℝ] StripLp (E := V) p :=
  Lp.operatorMultiplication p ((scalarField_memLp f hf B hB).toLp
    (fun z ↦ f z • ContinuousLinearMap.id ℝ V))

private theorem stripScalarL_ae (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (f : Point → ℝ) (hf : Continuous f) (B : ℝ) (hB : ∀ z, |f z| ≤ B)
    (x : StripLp (E := V) p) : stripScalarL p f hf B hB x =ᵐ[μ] fun z ↦ f z • x z := by
  let a := (scalarField_memLp (V := V) f hf B hB).toLp
    (fun z ↦ f z • ContinuousLinearMap.id ℝ V)
  filter_upwards [Lp.operatorMultiplication_ae a x, (scalarField_memLp (V := V) f hf B hB).coeFn_toLp]
    with z h₁ h₂
  change Lp.operatorMultiplication p a x z = _
  rw [h₁, h₂, smul_apply, ContinuousLinearMap.id_apply]

private def stripWeightRatioL (η : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripLp (E := V) p →L[ℝ] StripLp (E := V) p :=
  stripScalarL p (weightRatio η) (continuous_weightRatio η) (Real.exp |η|) (fun z ↦ by
    rw [abs_of_pos (weightRatio_pos η z)]
    exact weightRatio_le η z)

private theorem stripWeightRatioL_ae (η : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : StripLp (E := V) p) : stripWeightRatioL η p x =ᵐ[μ] fun z ↦ weightRatio η z • x z :=
  stripScalarL_ae p (weightRatio η) (continuous_weightRatio η) (Real.exp |η|) _ x

private theorem stripWeightRatioL_inverse (η : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : StripLp (E := V) p) : stripWeightRatioL (-η) p (stripWeightRatioL η p x) = x := by
  apply Lp.ext
  filter_upwards [stripWeightRatioL_ae (-η) p (stripWeightRatioL η p x), stripWeightRatioL_ae η p x]
    with z h₁ h₂
  rw [h₁, h₂, smul_smul, weightRatio_inverse, one_smul]

/-- The corresponding bounded equivalence on the actual equation targets. -/
def stripWeightTargetGauge (η : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    StripLp (E := V) p ≃L[ℝ] StripLp (E := V) p :=
  ContinuousLinearEquiv.equivOfInverse (stripWeightRatioL η p) (stripWeightRatioL (-η) p)
    (stripWeightRatioL_inverse η p) (fun x ↦ by
      simpa only [neg_neg] using (stripWeightRatioL_inverse (-η) p x))

theorem stripWeightTargetGauge_ae (η : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : StripLp (E := V) p) : stripWeightTargetGauge η p x =ᵐ[μ] fun z ↦
      Real.exp (η * (Real.sqrt (z.1 ^ 2 + 1) - |z.1|)) • x z :=
  stripWeightRatioL_ae η p x

private def stripWeightValueL (δ : ℝ) (planes : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : StripW1p δ planes p →L[ℝ] StripLp (E := V) p :=
  ((ContinuousLinearMap.fst ℝ V (V × V)).compLpL p μ).comp (StripW1p δ planes p).subtypeL

/-- The longitudinal logarithmic derivative reads the value slot on the target
completion after the smooth change of weight. -/
def stripWeightCorrection (δ η : ℝ) (planes : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : StripW1p δ planes p →L[ℝ] StripLp (E := V) p :=
  (stripScalarL p (fun z ↦ stripWeightLogDerivative η z.1)
    ((continuous_stripWeightLogDerivative η).comp continuous_fst) |η|
    (fun z ↦ abs_stripWeightLogDerivative_le η z.1)).comp (stripWeightValueL δ planes p)

theorem stripWeightCorrection_ae (δ η : ℝ) (planes : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] (x : StripW1p δ planes p) :
    stripWeightCorrection δ η planes p x =ᵐ[μ] fun z ↦ stripWeightLogDerivative η z.1 • (x.val z).1 := by
  filter_upwards [stripScalarL_ae p (fun z ↦ stripWeightLogDerivative η z.1)
      ((continuous_stripWeightLogDerivative η).comp continuous_fst) |η|
      (fun z ↦ abs_stripWeightLogDerivative_le η z.1) (stripWeightValueL δ planes p x),
    (ContinuousLinearMap.fst ℝ V (V × V)).coeFn_compLpL x.val] with z h₁ h₂
  exact h₁.trans (congrArg (fun v : V ↦ stripWeightLogDerivative η z.1 • v) h₂)

/-- The norm of the correction is bounded by the change of exponential rate. -/
theorem norm_stripWeightCorrection_le (δ η : ℝ) (planes : Bool → ℝ → Submodule ℝ V)
    (p : ℝ≥0∞) [Fact (1 ≤ p)] : ‖stripWeightCorrection δ η planes p‖ ≤ |η| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro x
  change ‖stripWeightCorrection δ η planes p x‖ ≤ |η| * ‖x.val‖
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [stripWeightCorrection_ae δ η planes p x] with z hz
  rw [hz, norm_smul, Real.norm_eq_abs]
  exact mul_le_mul (abs_stripWeightLogDerivative_le η z.1) (norm_fst_le _) (norm_nonneg _) (abs_nonneg _)

end Target

section Corner

variable {t : ℝ} (c : Corner t)

local notation "P" => (fun (side : Bool) (_ : ℝ) ↦
  ite (side = true) (upperCornerPlane c) (lowerCornerPlane c))

private theorem cornerStripDbar_ae (δ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (x : StripW1p δ P p) : cornerStripDbar c δ p x =ᵐ[μ] fun z ↦
      (x.val z).2.1 + cornerStructure c (x.val z).2.2 := by
  filter_upwards [blockStripJetOperator_ae δ P p (cornerDbarField c) x,
    (cornerDbarMemLp c).coeFn_toLp] with z hz hc
  change cornerDbarField c z = cornerDbarCoefficient c at hc
  rw [show cornerStripDbar c δ p x z = cornerDbarField c z (x.val z) from hz,
    hc, cornerDbarCoefficient_apply]

/-- Exact smooth conjugation of the native two-ended constant-corner operator.
The correction has a negative sign after moving the product-rule term to the operator side. -/
theorem cornerStripDbar_weightGauge (δ₁ δ₂ : ℝ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    (cornerStripDbar c δ₂ p - stripWeightCorrection δ₂ (δ₁ - δ₂) P p).comp
        (stripWeightGauge δ₁ δ₂ P p).toContinuousLinearMap =
      (stripWeightTargetGauge (δ₁ - δ₂) p).toContinuousLinearMap.comp
        (cornerStripDbar c δ₁ p) := by
  ext1 x
  apply Lp.ext
  let y := stripWeightGauge δ₁ δ₂ P p x
  let η := δ₁ - δ₂
  change (cornerStripDbar c δ₂ p y - stripWeightCorrection δ₂ η P p y : StripLp p) =ᵐ[μ]
    stripWeightTargetGauge η p (cornerStripDbar c δ₁ p x)
  filter_upwards [Lp.coeFn_sub (cornerStripDbar c δ₂ p y) (stripWeightCorrection δ₂ η P p y),
      cornerStripDbar_ae c δ₂ p y, stripWeightCorrection_ae δ₂ η P p y,
      stripWeightTargetGauge_ae η p (cornerStripDbar c δ₁ p x), cornerStripDbar_ae c δ₁ p x,
      stripWeightGauge_ae δ₁ δ₂ P p x] with z hsub hdy hcy htarget hdx hy
  change y.val z = _ at hy
  rw [hsub]
  simp only [Pi.sub_apply, hdy, hcy, htarget, hdx, hy, Prod.smul_fst, Prod.smul_snd,
    map_smul, smul_add]
  module

end Corner

end JainFirst.Native.Slice.Block
