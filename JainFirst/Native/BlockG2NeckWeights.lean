module

public import JainFirst.GluingSpliceWeights
public import JainFirst.NativeInterface.V2.Strips
public import JainFirst.Native.BlockFEnds
public import TauCeti.Analysis.SpecialFunctions.Sqrt
import all JainFirst.GluingSpliceWeights
import all JainFirst.NativeInterface.V2.Strips
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# Moving neck weights and the literal growing block norm

The source recovery estimate uses a weight centred at both thick components,
whereas V2 uses `exp (δ |s|)`. Their identity comparison is not uniform in neck
length. A smooth scalar change of section coordinates remedies this: its exact
action on raw jets is a shear with logarithmic derivative bounded by `2 δ`.

The formula below uses rounded absolute values so the change preserves smooth
compactly supported sections and every linear boundary plane. The raw jet
coefficient and its inverse have bounds independent of the neck length.
This is a norm-coordinate calculation, not an inverse for the native CR equation.
-/

public noncomputable section

open Filter Function MeasureTheory Metric Module Set TauCeti
open TauCeti.StripSobolev JainFirst.Floer
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

/-- A smooth absolute value, within one of the ordinary absolute value. -/
@[expose] def neckRadius (s : ℝ) : ℝ := Real.sqrt (1 + s ^ 2)

private theorem neckRadius_pos (s : ℝ) : 0 < neckRadius s :=
  Real.sqrt_pos.mpr (by positivity)

private theorem neckRadius_bounds (s : ℝ) : |s| ≤ neckRadius s ∧ neckRadius s ≤ |s| + 1 := by
  exact ⟨Real.abs_le_sqrt (by linarith), by
    simpa only [neckRadius] using
      (show Real.sqrt (1 + s ^ 2) ≤ |s| + 1 from by
        linarith [Real.sqrt_one_add_sq_sub_one_le_abs s])⟩

@[fun_prop] private theorem contDiff_neckRadius : ContDiff ℝ ∞ neckRadius := by
  exact (contDiff_const.add (contDiff_id.pow 2)).sqrt fun s ↦ by positivity

@[fun_prop] private theorem continuous_neckRadius : Continuous neckRadius :=
  contDiff_neckRadius.continuous

private theorem hasDerivAt_neckRadius (s : ℝ) :
    HasDerivAt neckRadius (s / neckRadius s) s := by
  unfold neckRadius
  have h := ((hasDerivAt_const s (1 : ℝ)).add ((hasDerivAt_id s).pow 2)).sqrt
    (by positivity : 1 + s ^ 2 ≠ 0)
  convert h using 1 <;> norm_num
  field_simp

/-- The moving neck exponent, with half-length `R`. -/
@[expose] def movingNeckExponent (R s : ℝ) : ℝ := neckRadius (neckRadius s - R)

/-- The smooth change taking a growing-weight section to moving-neck coordinates. -/
@[expose] def neckRescaling (δ R s : ℝ) : ℝ :=
  Real.exp (δ * (neckRadius s - movingNeckExponent R s))

/-- Its exact logarithmic longitudinal derivative. -/
@[expose] def neckLogDerivative (δ R s : ℝ) : ℝ :=
  δ * (s / neckRadius s) * (1 - (neckRadius s - R) / neckRadius (neckRadius s - R))

/-- The coordinate change is smooth in the source variable. -/
theorem contDiff_neckRescaling (δ R : ℝ) : ContDiff ℝ ∞ (neckRescaling δ R) := by
  unfold neckRescaling movingNeckExponent
  fun_prop

/-- The product rule uses precisely the displayed logarithmic derivative. -/
theorem hasDerivAt_neckRescaling (δ R s : ℝ) :
    HasDerivAt (neckRescaling δ R)
      (neckRescaling δ R s * neckLogDerivative δ R s) s := by
  have h₀ := hasDerivAt_neckRadius s
  have h₁ := (hasDerivAt_neckRadius (neckRadius s - R)).comp s (h₀.sub_const R)
  have hlog : HasDerivAt
      (fun x ↦ δ * (neckRadius x - neckRadius (neckRadius x - R)))
      (neckLogDerivative δ R s) s := by
    unfold neckLogDerivative
    convert (h₀.sub h₁).const_mul δ using 1 <;>
      (try funext x) <;> (try simp only [Pi.sub_apply, Function.comp_apply]); ring
  exact hlog.exp

/-- The shear constant is uniformly bounded, independently of neck length. -/
theorem abs_neckLogDerivative_le (δ R s : ℝ) (hδ : 0 ≤ δ) :
    |neckLogDerivative δ R s| ≤ 2 * δ := by
  have h₀ : |s / neckRadius s| ≤ 1 := Real.abs_div_sqrt_one_add_sq_le_one s
  have h₁ : |(neckRadius s - R) / neckRadius (neckRadius s - R)| ≤ 1 :=
    Real.abs_div_sqrt_one_add_sq_le_one _
  have h₂ : |1 - (neckRadius s - R) / neckRadius (neckRadius s - R)| ≤ 2 := by
    calc
      _ ≤ 1 + |(neckRadius s - R) / neckRadius (neckRadius s - R)| := by
        simpa only [abs_one] using abs_sub (1 : ℝ) _
      _ ≤ 2 := by linarith
  simp only [neckLogDerivative, abs_mul, abs_of_nonneg hδ]
  calc
    _ ≤ (δ * 1) * 2 :=
      mul_le_mul (mul_le_mul_of_nonneg_left h₀ hδ) h₂ (abs_nonneg _) (by positivity)
    _ = _ := by ring

open Slice.Block

/-- The literal three-slot raw block jet. -/
abbrev BlockJet := CornerCoordinates × CornerCoordinates × CornerCoordinates

/-- The literal coefficient changing growing raw block jets into moving neck jets. -/
def neckJetCoefficient (δ R : ℝ) (z : ℝ × ℝ) : BlockJet →L[ℝ] BlockJet :=
  Real.exp (δ * (neckRadius z.1 - |z.1|)) •
    StripGluing.jetWeightShear (neckLogDerivative δ R z.1)

/-- Its literal inverse coefficient. -/
def neckJetInverseCoefficient (δ R : ℝ) (z : ℝ × ℝ) : BlockJet →L[ℝ] BlockJet :=
  Real.exp (-(δ * (neckRadius z.1 - |z.1|))) •
    StripGluing.jetWeightShear (-neckLogDerivative δ R z.1)

/-- The forward change has a neck-independent bound in the exact raw jet norm. -/
theorem norm_neckJetCoefficient_le (δ R : ℝ) (hδ : 0 ≤ δ) (z : ℝ × ℝ) :
    ‖neckJetCoefficient δ R z‖ ≤ Real.exp δ * (1 + 2 * δ) := by
  rw [neckJetCoefficient, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hscale : Real.exp (δ * (neckRadius z.1 - |z.1|)) ≤ Real.exp δ := by
    apply Real.exp_le_exp.mpr
    nlinarith [(neckRadius_bounds z.1).2]
  have hshear : ‖StripGluing.jetWeightShear (V := CornerCoordinates)
      (neckLogDerivative δ R z.1)‖ ≤ 1 + 2 * δ := by
    have h₀ := StripGluing.norm_jetWeightShear_le
      (V := CornerCoordinates) (neckLogDerivative δ R z.1)
    have h₁ := abs_neckLogDerivative_le δ R z.1 hδ
    linarith
  exact mul_le_mul hscale hshear
    (norm_nonneg _) (Real.exp_nonneg _)

/-- The inverse change is uniformly bounded as well. -/
theorem norm_neckJetInverseCoefficient_le (δ R : ℝ) (hδ : 0 ≤ δ) (z : ℝ × ℝ) :
    ‖neckJetInverseCoefficient δ R z‖ ≤ 1 + 2 * δ := by
  rw [neckJetInverseCoefficient, norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hscale : Real.exp (-(δ * (neckRadius z.1 - |z.1|))) ≤ 1 := by
    rw [Real.exp_le_one_iff]
    nlinarith [(neckRadius_bounds z.1).1]
  have hshear := StripGluing.norm_jetWeightShear_le
    (V := CornerCoordinates) (-neckLogDerivative δ R z.1)
  rw [abs_neg] at hshear
  have hshear' : ‖StripGluing.jetWeightShear (V := CornerCoordinates)
      (-neckLogDerivative δ R z.1)‖ ≤ 1 + 2 * δ := by
    have h := abs_neckLogDerivative_le δ R z.1 hδ
    linarith
  simpa only [one_mul] using mul_le_mul hscale
    hshear'
    (norm_nonneg _) (by positivity : 0 ≤ (1 : ℝ))

/-- Both coefficients are exact inverses, not just norm comparisons. -/
theorem neckJetInverseCoefficient_apply (δ R : ℝ) (z : ℝ × ℝ) (x : BlockJet) :
    neckJetInverseCoefficient δ R z (neckJetCoefficient δ R z x) = x := by
  simp only [neckJetInverseCoefficient, neckJetCoefficient, smul_apply,
    map_smul, smul_smul, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_smul]
  exact StripGluing.jetWeightShear_neg_apply _ x

/-- The reverse inverse identity holds in the same literal coordinates. -/
theorem neckJetCoefficient_inverse_apply (δ R : ℝ) (z : ℝ × ℝ) (x : BlockJet) :
    neckJetCoefficient δ R z (neckJetInverseCoefficient δ R z x) = x := by
  simp only [neckJetInverseCoefficient, neckJetCoefficient, smul_apply,
    map_smul, smul_smul, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_smul]
  simpa only [neg_neg] using StripGluing.jetWeightShear_neg_apply
    (-neckLogDerivative δ R z.1) x

/-- The actual moving weighted jet after the stated smooth source rescaling. -/
def movingNeckJet (δ R : ℝ) (ξ : ℝ × ℝ → CornerCoordinates) (z : ℝ × ℝ) : BlockJet :=
  Real.exp (δ * movingNeckExponent R z.1) •
    (ξ z, fderivWithin ℝ ξ closedStrip z (1, 0), fderivWithin ℝ ξ closedStrip z (0, 1))

/-- This is an exact coordinate change on actual first derivatives, including the
derivative of the scalar rescaling. The input jet is V2's literal growing raw jet. -/
theorem movingNeckJet_rescale (δ R : ℝ) {ξ : ℝ × ℝ → CornerCoordinates}
    {z : ℝ × ℝ} (hz : z ∈ closedStrip)
    (hξ : DifferentiableWithinAt ℝ ξ closedStrip z) :
    movingNeckJet δ R (fun w ↦ neckRescaling δ R w.1 • ξ w) z =
      neckJetCoefficient δ R z (NativeInterface.V2.stripJet δ ξ z) := by
  have hscalar := (hasDerivAt_neckRescaling δ R z.1).hasFDerivAt.comp z
    (hasFDerivAt_fst (p := z))
  have huniq : UniqueDiffWithinAt ℝ closedStrip z := by
    have heq : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by ext w; simp
    rw [heq]
    exact (uniqueDiffOn_univ.prod uniqueDiffOn_Icc_zero_one) z ⟨mem_univ _, hz⟩
  have hd := (hscalar.hasFDerivWithinAt.smul hξ.hasFDerivWithinAt).fderivWithin huniq
  simp only [Function.comp_def, Pi.smul_def'] at hd
  have hDs := congrArg (fun D : (ℝ × ℝ) →L[ℝ] CornerCoordinates ↦ D (1, 0)) hd
  have hDt := congrArg (fun D : (ℝ × ℝ) →L[ℝ] CornerCoordinates ↦ D (0, 1)) hd
  simp only [add_apply, smul_apply, ContinuousLinearMap.smulRight_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.toSpanSingleton_apply,
    ContinuousLinearMap.coe_fst', one_smul, zero_smul, add_zero] at hDs hDt
  have he : Real.exp (δ * movingNeckExponent R z.1) * neckRescaling δ R z.1 =
      Real.exp (δ * neckRadius z.1) := by
    rw [neckRescaling, ← Real.exp_add]
    congr 1
    ring
  have he' : Real.exp (δ * (neckRadius z.1 - |z.1|)) * Real.exp (δ * |z.1|) =
      Real.exp (δ * neckRadius z.1) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have hcoeff : Real.exp (δ * movingNeckExponent R z.1) *
      (neckRescaling δ R z.1 * neckLogDerivative δ R z.1) =
        Real.exp (δ * neckRadius z.1) * neckLogDerivative δ R z.1 := by
    rw [← mul_assoc, he]
  have hcoeff' : Real.exp (δ * (neckRadius z.1 - |z.1|)) *
      (neckLogDerivative δ R z.1 * Real.exp (δ * |z.1|)) =
        Real.exp (δ * neckRadius z.1) * neckLogDerivative δ R z.1 := by
    calc
      _ = (Real.exp (δ * (neckRadius z.1 - |z.1|)) * Real.exp (δ * |z.1|)) *
          neckLogDerivative δ R z.1 := by ring
      _ = _ := by rw [he']
  simp only [movingNeckJet, hDs, hDt, neckJetCoefficient, NativeInterface.V2.stripJet,
    smul_apply, StripGluing.jetWeightShear_apply, Prod.smul_mk,
    smul_add, smul_smul, he, he', hcoeff, hcoeff']

@[fun_prop] private theorem continuous_neckLogDerivative (δ R : ℝ) :
    Continuous (neckLogDerivative δ R) := by
  unfold neckLogDerivative
  have h₀ : Continuous (fun s : ℝ ↦ s / neckRadius s) :=
    continuous_id.div continuous_neckRadius (fun s ↦ (neckRadius_pos s).ne')
  have h₁ : Continuous (fun s : ℝ ↦
      (neckRadius s - R) / neckRadius (neckRadius s - R)) :=
    (continuous_neckRadius.sub continuous_const).div
      (continuous_neckRadius.comp (continuous_neckRadius.sub continuous_const))
      (fun s ↦ (neckRadius_pos (neckRadius s - R)).ne')
  exact (continuous_const.mul h₀).mul (continuous_const.sub h₁)

private theorem continuous_jetWeightShear :
    Continuous (StripGluing.jetWeightShear (V := CornerCoordinates)) := by
  let B : BlockJet →L[ℝ] BlockJet :=
    (ContinuousLinearMap.inr ℝ CornerCoordinates (CornerCoordinates × CornerCoordinates)).comp
      ((ContinuousLinearMap.inl ℝ CornerCoordinates CornerCoordinates).comp
        (ContinuousLinearMap.fst ℝ CornerCoordinates (CornerCoordinates × CornerCoordinates)))
  have heq : StripGluing.jetWeightShear (V := CornerCoordinates) =
      fun c : ℝ ↦ ContinuousLinearMap.id ℝ BlockJet + c • B := by
    funext c
    apply ContinuousLinearMap.ext
    intro x
    simp [B, StripGluing.jetWeightShear_apply, Prod.add_def]
  rw [heq]
  exact continuous_const.add (continuous_id.smul continuous_const)

private theorem continuous_neckJetCoefficient (δ R : ℝ) :
    Continuous (neckJetCoefficient δ R) := by
  exact (by fun_prop : Continuous
    (fun z : ℝ × ℝ ↦ Real.exp (δ * (neckRadius z.1 - |z.1|)))).smul
      (continuous_jetWeightShear.comp ((continuous_neckLogDerivative δ R).comp continuous_fst))

private theorem continuous_neckJetInverseCoefficient (δ R : ℝ) :
    Continuous (neckJetInverseCoefficient δ R) := by
  exact (by fun_prop : Continuous
    (fun z : ℝ × ℝ ↦ Real.exp (-(δ * (neckRadius z.1 - |z.1|))))).smul
      (continuous_jetWeightShear.comp
        (((continuous_neckLogDerivative δ R).comp continuous_fst).neg))

private theorem memLp_neckJetCoefficient (δ R : ℝ) (hδ : 0 ≤ δ) :
    MemLp (neckJetCoefficient δ R) ∞ (volume.restrict openStrip) :=
  memLp_top_of_bound (continuous_neckJetCoefficient δ R).aestronglyMeasurable
    (Real.exp δ * (1 + 2 * δ)) (ae_of_all _ (norm_neckJetCoefficient_le δ R hδ))

private theorem memLp_neckJetInverseCoefficient (δ R : ℝ) (hδ : 0 ≤ δ) :
    MemLp (neckJetInverseCoefficient δ R) ∞ (volume.restrict openStrip) :=
  memLp_top_of_bound (continuous_neckJetInverseCoefficient δ R).aestronglyMeasurable
    (1 + 2 * δ) (ae_of_all _ (norm_neckJetInverseCoefficient_le δ R hδ))

section Completed

variable (δ : ℝ) (hδ : 0 ≤ δ) (R : ℝ) (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- The source-coordinate change on the exact ambient `Lp` space of V2 raw block jets. -/
def neckJetLp : Lp BlockJet q (volume.restrict openStrip) →L[ℝ]
    Lp BlockJet q (volume.restrict openStrip) :=
  Lp.operatorMultiplication q
    ((memLp_neckJetCoefficient δ R hδ).toLp (neckJetCoefficient δ R))

/-- The completed inverse, in the same literal norm and measure. -/
def neckJetLpInverse : Lp BlockJet q (volume.restrict openStrip) →L[ℝ]
    Lp BlockJet q (volume.restrict openStrip) :=
  Lp.operatorMultiplication q
    ((memLp_neckJetInverseCoefficient δ R hδ).toLp (neckJetInverseCoefficient δ R))

/-- The completed forward map has the actual geometric coefficient almost everywhere. -/
theorem neckJetLp_ae (x : Lp BlockJet q (volume.restrict openStrip)) :
    neckJetLp δ hδ R q x =ᵐ[volume.restrict openStrip]
      fun z ↦ neckJetCoefficient δ R z (x z) := by
  filter_upwards [Lp.operatorMultiplication_ae
    ((memLp_neckJetCoefficient δ R hδ).toLp (neckJetCoefficient δ R)) x,
    (memLp_neckJetCoefficient δ R hδ).coeFn_toLp] with z hz hM
  exact hz.trans (congrArg (fun M : BlockJet →L[ℝ] BlockJet ↦ M (x z)) hM)

/-- The inverse has its actual pointwise inverse coefficient almost everywhere. -/
theorem neckJetLpInverse_ae (x : Lp BlockJet q (volume.restrict openStrip)) :
    neckJetLpInverse δ hδ R q x =ᵐ[volume.restrict openStrip]
      fun z ↦ neckJetInverseCoefficient δ R z (x z) := by
  filter_upwards [Lp.operatorMultiplication_ae
    ((memLp_neckJetInverseCoefficient δ R hδ).toLp (neckJetInverseCoefficient δ R)) x,
    (memLp_neckJetInverseCoefficient δ R hδ).coeFn_toLp] with z hz hM
  exact hz.trans (congrArg (fun M : BlockJet →L[ℝ] BlockJet ↦ M (x z)) hM)

/-- The forward map has a bound uniform in `R`, in V2's actual measure and product norm. -/
theorem norm_neckJetLp_apply_le (x : Lp BlockJet q (volume.restrict openStrip)) :
    ‖neckJetLp δ hδ R q x‖ ≤ Real.exp δ * (1 + 2 * δ) * ‖x‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [neckJetLp_ae δ hδ R q x] with z hz
  rw [hz]
  exact ((neckJetCoefficient δ R z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_neckJetCoefficient_le δ R hδ z) (norm_nonneg _))

/-- The completed inverse bound is also uniform in neck length. -/
theorem norm_neckJetLpInverse_apply_le (x : Lp BlockJet q (volume.restrict openStrip)) :
    ‖neckJetLpInverse δ hδ R q x‖ ≤ (1 + 2 * δ) * ‖x‖ := by
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [neckJetLpInverse_ae δ hδ R q x] with z hz
  rw [hz]
  exact ((neckJetInverseCoefficient δ R z).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right (norm_neckJetInverseCoefficient_le δ R hδ z) (norm_nonneg _))

/-- The completed inverse is exact on every raw jet field. -/
theorem neckJetLpInverse_apply (x : Lp BlockJet q (volume.restrict openStrip)) :
    neckJetLpInverse δ hδ R q (neckJetLp δ hδ R q x) = x := by
  apply Lp.ext
  filter_upwards [neckJetLpInverse_ae δ hδ R q (neckJetLp δ hδ R q x),
    neckJetLp_ae δ hδ R q x] with z hz hw
  rw [hz, hw, neckJetInverseCoefficient_apply]

/-- The reverse inverse identity holds on the same completed space. -/
theorem neckJetLp_apply_inverse (x : Lp BlockJet q (volume.restrict openStrip)) :
    neckJetLp δ hδ R q (neckJetLpInverse δ hδ R q x) = x := by
  apply Lp.ext
  filter_upwards [neckJetLp_ae δ hδ R q (neckJetLpInverse δ hδ R q x),
    neckJetLpInverse_ae δ hδ R q x] with z hz hw
  rw [hz, hw, neckJetCoefficient_inverse_apply]

/-- The exact raw block jets and the actual smoothly rescaled moving-neck jets
satisfy V2's two-sided uniform norm-comparison proposition for every neck length. -/
theorem neckJet_uniformNormComparison :
    NativeInterface.V2.UniformNormComparison
      (W := Lp BlockJet q (volume.restrict openStrip)) (univ : Set ℝ)
      (fun _ x ↦ ‖x‖) (fun R x ↦ ‖neckJetLp δ hδ R q x‖) := by
  refine ⟨Real.exp δ * (1 + 2 * δ), by positivity, ?_⟩
  intro R _ x
  have he := norm_neckJetLpInverse_apply_le δ hδ R q (neckJetLp δ hδ R q x)
  rw [neckJetLpInverse_apply] at he
  refine ⟨he.trans ?_, norm_neckJetLp_apply_le δ hδ R q x⟩
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  nlinarith [Real.one_le_exp_iff.mpr hδ]

end Completed

end JainFirst.Native.BlockG2
