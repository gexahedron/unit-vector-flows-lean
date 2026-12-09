module

public import JainFirst.Native.BlockG2NeckWeights
import all JainFirst.Native.BlockG2NeckWeights
import all JainFirst.NativeInterface.V2.Strips
import TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication

/-!
# Target coordinates accompanying the actual moving-neck source change

Rescaling a physical target field by the same smooth factor as a source field
converts its moving weight to the rounded growing weight. Relative to the
literal V2 weight, the remaining multiplier is independent of neck length.
Both maps below act on the entire literal V2 target and are bounded inverses.
This is a target-coordinate calculation, not a construction of a CR inverse.
-/

public noncomputable section

open Filter Function MeasureTheory Module Set TauCeti JainFirst.Floer
open scoped ENNReal Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 400000

open Slice.Block

/-- The exact remaining target coefficient after smooth physical neck rescaling. -/
@[expose] def neckTargetCoefficient (δ : ℝ) (z : ℝ × ℝ) :
    CornerCoordinates →L[ℝ] CornerCoordinates :=
  Real.exp (δ * (neckRadius z.1 - |z.1|)) • ContinuousLinearMap.id ℝ _

/-- The actual inverse target coefficient in the same fixed block coordinates. -/
@[expose] def neckTargetInverseCoefficient (δ : ℝ) (z : ℝ × ℝ) :
    CornerCoordinates →L[ℝ] CornerCoordinates :=
  Real.exp (-(δ * (neckRadius z.1 - |z.1|))) • ContinuousLinearMap.id ℝ _

/-- The coefficient is obtained by rescaling the actual weighted target field. -/
theorem movingTarget_rescale (δ R : ℝ) (f : ℝ × ℝ → CornerCoordinates) (z : ℝ × ℝ) :
    Real.exp (δ * movingNeckExponent R z.1) • (neckRescaling δ R z.1 • f z) =
      neckTargetCoefficient δ z (Real.exp (δ * |z.1|) • f z) := by
  simp only [neckTargetCoefficient, neckRescaling, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul, ← Real.exp_add]
  congr 2
  ring

/-- The source and target changes retain the complete zeroth-order weight derivative.
This reuses the integrated full quasilinear-coefficient conjugation theorem. -/
theorem neck_fullJetCoefficient_conjugation (δ R : ℝ) (z : ℝ × ℝ)
    (a : CornerCoordinates →L[ℝ] CornerCoordinates)
    (da : CornerCoordinates →L[ℝ] CornerCoordinates →L[ℝ] CornerCoordinates)
    (dg : CornerCoordinates →L[ℝ] CornerCoordinates) (b : CornerCoordinates)
    (x : BlockJet) :
    StripGluing.quasilinearJetCoefficient a da dg b (neckJetCoefficient δ R z x) =
      neckTargetCoefficient δ z
        (StripGluing.quasilinearJetCoefficient a da dg b x +
          neckLogDerivative δ R z.1 • x.1) := by
  have he := congrArg (fun A : BlockJet →L[ℝ] CornerCoordinates ↦ A x)
    (StripGluing.quasilinearJetCoefficient_comp_weightShear a da dg b
      (-neckLogDerivative δ R z.1))
  simp only [ContinuousLinearMap.comp_apply, sub_apply, smul_apply,
    ContinuousLinearMap.coe_fst', neg_neg, neg_smul, sub_neg_eq_add] at he
  change StripGluing.quasilinearJetCoefficient a da dg b
      (Real.exp (δ * (neckRadius z.1 - |z.1|)) •
        StripGluing.jetWeightShear (neckLogDerivative δ R z.1) x) = _
  rw [map_smul, he]
  rfl

private theorem norm_neckTargetCoefficient_le (δ : ℝ) (hδ : 0 ≤ δ) (z : ℝ × ℝ) :
    ‖neckTargetCoefficient δ z‖ ≤ Real.exp δ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (Real.exp_nonneg _)
  intro x
  change ‖Real.exp (δ * (neckRadius z.1 - |z.1|)) • x‖ ≤ _
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_exp.mpr
  have h := (neckRadius_bounds z.1).2
  nlinarith

private theorem norm_neckTargetInverseCoefficient_le (δ : ℝ) (hδ : 0 ≤ δ)
    (z : ℝ × ℝ) : ‖neckTargetInverseCoefficient δ z‖ ≤ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ zero_le_one
  intro x
  change ‖Real.exp (-(δ * (neckRadius z.1 - |z.1|))) • x‖ ≤ 1 * ‖x‖
  rw [norm_smul, Real.norm_of_nonneg (Real.exp_nonneg _)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply Real.exp_le_one_iff.mpr
  have h := (neckRadius_bounds z.1).1
  nlinarith

/-- The complete coefficient change is a uniformly small zeroth-order perturbation,
with bound independent of neck length and of the principal coefficient. -/
theorem norm_neck_fullJetCoefficient_error_le (δ R : ℝ) (hδ : 0 ≤ δ) (z : ℝ × ℝ)
    (a : CornerCoordinates →L[ℝ] CornerCoordinates)
    (da : CornerCoordinates →L[ℝ] CornerCoordinates →L[ℝ] CornerCoordinates)
    (dg : CornerCoordinates →L[ℝ] CornerCoordinates) (b : CornerCoordinates) :
    ‖(StripGluing.quasilinearJetCoefficient a da dg b).comp (neckJetCoefficient δ R z) -
        (neckTargetCoefficient δ z).comp
          (StripGluing.quasilinearJetCoefficient a da dg b)‖ ≤ Real.exp δ * (2 * δ) := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  simp only [sub_apply, ContinuousLinearMap.comp_apply,
    neck_fullJetCoefficient_conjugation, map_add, add_sub_cancel_left]
  calc
    _ ≤ Real.exp δ * ‖neckLogDerivative δ R z.1 • x.1‖ :=
      ((neckTargetCoefficient δ z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right (norm_neckTargetCoefficient_le δ hδ z) (norm_nonneg _))
    _ ≤ Real.exp δ * ((2 * δ) * ‖x‖) := by
      apply mul_le_mul_of_nonneg_left _ (Real.exp_nonneg _)
      rw [norm_smul, Real.norm_eq_abs]
      exact mul_le_mul (abs_neckLogDerivative_le δ R z.1 hδ) (norm_fst_le x)
        (norm_nonneg _) (by positivity)
    _ = _ := by ring

private theorem memLp_neckTargetCoefficient (δ : ℝ) (hδ : 0 ≤ δ) :
    MemLp (neckTargetCoefficient δ) ∞ (volume.restrict openStrip) := by
  apply memLp_top_of_bound
    (show Continuous (neckTargetCoefficient δ) by
      unfold neckTargetCoefficient
      fun_prop).aestronglyMeasurable (Real.exp δ)
  exact ae_of_all _ (norm_neckTargetCoefficient_le δ hδ)

private theorem memLp_neckTargetInverseCoefficient (δ : ℝ) (hδ : 0 ≤ δ) :
    MemLp (neckTargetInverseCoefficient δ) ∞ (volume.restrict openStrip) := by
  apply memLp_top_of_bound
    (show Continuous (neckTargetInverseCoefficient δ) by
      unfold neckTargetInverseCoefficient
      fun_prop).aestronglyMeasurable 1
  exact ae_of_all _ (norm_neckTargetInverseCoefficient_le δ hδ)

variable (δ : ℝ) (hδ : 0 ≤ δ) (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- The target-coordinate change on the entire literal V2 block target. -/
def neckTargetLp : NativeInterface.V2.StripLp (E := CornerCoordinates) q →L[ℝ]
    NativeInterface.V2.StripLp (E := CornerCoordinates) q :=
  Lp.operatorMultiplication q
    ((memLp_neckTargetCoefficient δ hδ).toLp (neckTargetCoefficient δ))

/-- Its bounded inverse on that same entire target. -/
def neckTargetLpInverse : NativeInterface.V2.StripLp (E := CornerCoordinates) q →L[ℝ]
    NativeInterface.V2.StripLp (E := CornerCoordinates) q :=
  Lp.operatorMultiplication q
    ((memLp_neckTargetInverseCoefficient δ hδ).toLp (neckTargetInverseCoefficient δ))

/-- Forward target coordinates have the displayed physical multiplier almost everywhere. -/
theorem neckTargetLp_ae (x : NativeInterface.V2.StripLp (E := CornerCoordinates) q) :
    neckTargetLp δ hδ q x =ᵐ[volume.restrict openStrip]
      fun z ↦ neckTargetCoefficient δ z (x z) := by
  filter_upwards [Lp.operatorMultiplication_ae
    ((memLp_neckTargetCoefficient δ hδ).toLp (neckTargetCoefficient δ)) x,
    (memLp_neckTargetCoefficient δ hδ).coeFn_toLp] with z hz hM
  exact hz.trans (congrArg (fun A : CornerCoordinates →L[ℝ] CornerCoordinates ↦ A (x z)) hM)

/-- The inverse has its corresponding actual almost-everywhere multiplier. -/
theorem neckTargetLpInverse_ae (x : NativeInterface.V2.StripLp (E := CornerCoordinates) q) :
    neckTargetLpInverse δ hδ q x =ᵐ[volume.restrict openStrip]
      fun z ↦ neckTargetInverseCoefficient δ z (x z) := by
  filter_upwards [Lp.operatorMultiplication_ae
    ((memLp_neckTargetInverseCoefficient δ hδ).toLp (neckTargetInverseCoefficient δ)) x,
    (memLp_neckTargetInverseCoefficient δ hδ).coeFn_toLp] with z hz hM
  exact hz.trans (congrArg (fun A : CornerCoordinates →L[ℝ] CornerCoordinates ↦ A (x z)) hM)

private theorem coefficient_inverse (z : ℝ × ℝ) (x : CornerCoordinates) :
    neckTargetInverseCoefficient δ z (neckTargetCoefficient δ z x) = x := by
  simp only [neckTargetCoefficient, neckTargetInverseCoefficient, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul, ← Real.exp_add, neg_add_cancel,
    Real.exp_zero, one_smul]

private theorem inverse_coefficient (z : ℝ × ℝ) (x : CornerCoordinates) :
    neckTargetCoefficient δ z (neckTargetInverseCoefficient δ z x) = x := by
  simp only [neckTargetCoefficient, neckTargetInverseCoefficient, smul_apply,
    ContinuousLinearMap.id_apply, smul_smul, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_smul]

/-- Both target norm coordinates are bounded uniformly in every neck length. -/
theorem neckTargetLp_norm_bounds (x : NativeInterface.V2.StripLp (E := CornerCoordinates) q) :
    ‖neckTargetLp δ hδ q x‖ ≤ Real.exp δ * ‖x‖ ∧
      ‖neckTargetLpInverse δ hδ q x‖ ≤ ‖x‖ := by
  constructor
  · apply Lp.norm_le_mul_norm_of_ae_le_mul
    filter_upwards [neckTargetLp_ae δ hδ q x] with z hz
    rw [hz]
    exact ((neckTargetCoefficient δ z).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right (norm_neckTargetCoefficient_le δ hδ z) (norm_nonneg _))
  · have h : ‖neckTargetLpInverse δ hδ q x‖ ≤ 1 * ‖x‖ := by
      apply Lp.norm_le_mul_norm_of_ae_le_mul
      filter_upwards [neckTargetLpInverse_ae δ hδ q x] with z hz
      rw [hz]
      exact ((neckTargetInverseCoefficient δ z).le_opNorm _).trans
        (mul_le_mul_of_nonneg_right
          (norm_neckTargetInverseCoefficient_le δ hδ z) (norm_nonneg _))
    simpa only [one_mul] using h

/-- The completed target maps are genuine two-sided inverses. -/
theorem neckTargetLp_inverse (x : NativeInterface.V2.StripLp (E := CornerCoordinates) q) :
    neckTargetLpInverse δ hδ q (neckTargetLp δ hδ q x) = x ∧
      neckTargetLp δ hδ q (neckTargetLpInverse δ hδ q x) = x := by
  constructor
  · apply Lp.ext
    filter_upwards [neckTargetLpInverse_ae δ hδ q (neckTargetLp δ hδ q x),
      neckTargetLp_ae δ hδ q x] with z hz hw
    rw [hz, hw, coefficient_inverse]
  · apply Lp.ext
    filter_upwards [neckTargetLp_ae δ hδ q (neckTargetLpInverse δ hδ q x),
      neckTargetLpInverse_ae δ hδ q x] with z hz hw
    rw [hz, hw, inverse_coefficient]

/-- The entire native target, with a bounded inverse realized by the physical multiplier. -/
def neckTargetCoordinateEquiv : NativeInterface.V2.StripLp (E := CornerCoordinates) q ≃L[ℝ]
    NativeInterface.V2.StripLp (E := CornerCoordinates) q where
  toLinearMap := (neckTargetLp δ hδ q).toLinearMap
  invFun := neckTargetLpInverse δ hδ q
  left_inv x := (neckTargetLp_inverse δ hδ q x).1
  right_inv x := (neckTargetLp_inverse δ hδ q x).2
  continuous_toFun := (neckTargetLp δ hδ q).continuous
  continuous_invFun := (neckTargetLpInverse δ hδ q).continuous

/-- Exact V2 uniform norm comparison for the entire accompanying target coordinates. -/
theorem neckTarget_uniformNormComparison :
    NativeInterface.V2.UniformNormComparison
      (W := NativeInterface.V2.StripLp (E := CornerCoordinates) q) (univ : Set ℝ)
      (fun _ x ↦ ‖x‖) (fun _ x ↦ ‖neckTargetLp δ hδ q x‖) := by
  refine ⟨Real.exp δ, Real.exp_pos _, fun _ _ x ↦ ?_⟩
  have he := (neckTargetLp_norm_bounds δ hδ q (neckTargetLp δ hδ q x)).2
  rw [(neckTargetLp_inverse δ hδ q x).1] at he
  refine ⟨he.trans ?_, (neckTargetLp_norm_bounds δ hδ q x).1⟩
  exact le_mul_of_one_le_left (norm_nonneg _) (Real.one_le_exp_iff.mpr hδ)

end JainFirst.Native.BlockG2
