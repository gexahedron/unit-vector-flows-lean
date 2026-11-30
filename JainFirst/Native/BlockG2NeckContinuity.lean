module

public import JainFirst.Native.BlockG2NeckWeights
import all JainFirst.Native.BlockG2NeckWeights
import all Mathlib.Basic.Real.Basic
import all Mathlib.MeasureTheory.Function.LpSpace.Basic
import all TauCeti.MeasureTheory.Function.Lp.Operator.LpMultiplication
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Parameter continuity of the actual neck norm coordinates

The smooth change of raw section coordinates is norm-continuous in neck length.
The proof gives a uniform Lipschitz bound on its actual jet coefficient, then
on the completed multiplication operator. This supplies continuity of the norm
adaptation itself. It does not assert continuity of native CR right inverses.
-/

public noncomputable section

open Filter Function MeasureTheory Module Set TauCeti JainFirst.Floer
open scoped ENNReal NNReal Topology

namespace JainFirst.Native.BlockG2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

open Slice.Block

private theorem lipschitz_neckRadiusRatio :
    LipschitzWith 1 (fun s : ℝ ↦ s / neckRadius s) := by
  have ha : LipschitzWith 1 Real.arctan := by
    apply lipschitzOnWith_univ.mp
    apply (convex_univ : Convex ℝ (univ : Set ℝ)).lipschitzOnWith_of_nnNorm_hasDerivWithin_le
      (fun x _ ↦ (Real.hasDerivAt_arctan x).hasDerivWithinAt)
    intro x _
    change ‖1 / (1 + x ^ 2)‖ ≤ (1 : ℝ)
    rw [Real.norm_of_nonneg (by positivity)]
    apply (div_le_one (by positivity : (0 : ℝ) < 1 + x ^ 2)).mpr
    nlinarith [sq_nonneg x]
  simpa only [one_mul, Function.comp_def, Real.sin_arctan, neckRadius] using
    Real.lipschitzWith_sin.comp ha

/-- The actual logarithmic jet-shear coefficient is uniformly Lipschitz in neck length. -/
theorem abs_neckLogDerivative_sub_le (δ R S s : ℝ) (hδ : 0 ≤ δ) :
    |neckLogDerivative δ R s - neckLogDerivative δ S s| ≤ δ * |R - S| := by
  have hratio : |s / neckRadius s| ≤ 1 := Real.abs_div_sqrt_one_add_sq_le_one s
  have hdiff : |(neckRadius s - S) / neckRadius (neckRadius s - S) -
      (neckRadius s - R) / neckRadius (neckRadius s - R)| ≤ |R - S| := by
    simpa only [Real.norm_eq_abs, NNReal.coe_one, one_mul, sub_sub_sub_cancel_left] using
      lipschitz_neckRadiusRatio.norm_sub_le (neckRadius s - S) (neckRadius s - R)
  have heq : neckLogDerivative δ R s - neckLogDerivative δ S s =
      δ * (s / neckRadius s) *
        ((neckRadius s - S) / neckRadius (neckRadius s - S) -
          (neckRadius s - R) / neckRadius (neckRadius s - R)) := by
    unfold neckLogDerivative
    ring
  rw [heq, abs_mul, abs_mul, abs_of_nonneg hδ]
  calc
    _ ≤ (δ * 1) * |R - S| :=
      mul_le_mul (mul_le_mul_of_nonneg_left hratio hδ) hdiff
        (abs_nonneg _) (by positivity)
    _ = _ := by ring

private theorem norm_jetWeightShear_sub_le (a b : ℝ) :
    ‖StripGluing.jetWeightShear (V := CornerCoordinates) a -
      StripGluing.jetWeightShear b‖ ≤ |a - b| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg _)
  intro x
  have heq : ((StripGluing.jetWeightShear (V := CornerCoordinates) a -
      StripGluing.jetWeightShear (V := CornerCoordinates) b) : BlockJet →L[ℝ] BlockJet) x =
        (0, (a - b) • x.1, 0) := by
    simp only [sub_apply, StripGluing.jetWeightShear_apply, Prod.mk_sub_mk]
    congr 1
    · exact sub_self _
    · congr 1
      · simp only [sub_smul]
        abel
      · exact sub_self _
  rw [heq]
  have hnonneg : 0 ≤ |a - b| * ‖x.1‖ := mul_nonneg (abs_nonneg _) (norm_nonneg _)
  simpa only [Prod.norm_def, norm_zero, norm_smul, Real.norm_eq_abs,
    max_eq_left hnonneg, max_eq_right hnonneg] using
      mul_le_mul_of_nonneg_left (norm_fst_le x) (abs_nonneg (a - b))

/-- The actual geometric jet coefficient has a uniform neck-parameter difference bound. -/
theorem norm_neckJetCoefficient_sub_le (δ R S : ℝ) (hδ : 0 ≤ δ) (z : ℝ × ℝ) :
    ‖neckJetCoefficient δ R z - neckJetCoefficient δ S z‖ ≤
      Real.exp δ * δ * |R - S| := by
  rw [neckJetCoefficient, neckJetCoefficient, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hweight : Real.exp (δ * (neckRadius z.1 - |z.1|)) ≤ Real.exp δ := by
    apply Real.exp_le_exp.mpr
    have h := (neckRadius_bounds z.1).2
    nlinarith
  have hcoef := (norm_jetWeightShear_sub_le (neckLogDerivative δ R z.1)
    (neckLogDerivative δ S z.1)).trans (abs_neckLogDerivative_sub_le δ R S z.1 hδ)
  exact (mul_le_mul hweight hcoef (norm_nonneg _) (Real.exp_nonneg _)).trans_eq (by ring)

/-- The inverse geometric coefficient also has a uniform neck-parameter difference bound. -/
theorem norm_neckJetInverseCoefficient_sub_le (δ R S : ℝ) (hδ : 0 ≤ δ) (z : ℝ × ℝ) :
    ‖neckJetInverseCoefficient δ R z - neckJetInverseCoefficient δ S z‖ ≤
      δ * |R - S| := by
  rw [neckJetInverseCoefficient, neckJetInverseCoefficient, ← smul_sub, norm_smul,
    Real.norm_of_nonneg (Real.exp_nonneg _)]
  have hweight : Real.exp (-(δ * (neckRadius z.1 - |z.1|))) ≤ 1 := by
    apply Real.exp_le_one_iff.mpr
    have h := (neckRadius_bounds z.1).1
    nlinarith
  have hcoef : ‖StripGluing.jetWeightShear (V := CornerCoordinates)
        (-neckLogDerivative δ R z.1) -
      StripGluing.jetWeightShear (-neckLogDerivative δ S z.1)‖ ≤ δ * |R - S| := by
    have h := norm_jetWeightShear_sub_le (-neckLogDerivative δ R z.1)
      (-neckLogDerivative δ S z.1)
    rw [neg_sub_neg, abs_sub_comm] at h
    exact h.trans (abs_neckLogDerivative_sub_le δ R S z.1 hδ)
  exact (mul_le_mul hweight hcoef (norm_nonneg _) (by positivity)).trans_eq (one_mul _)

section Completed

variable (δ : ℝ) (hδ : 0 ≤ δ) (q : ℝ≥0∞) [Fact (1 ≤ q)]

/-- The same uniform difference estimate holds on the exact completed V2 raw jet space. -/
theorem norm_neckJetLp_sub_le (R S : ℝ) :
    ‖neckJetLp δ hδ R q - neckJetLp δ hδ S q‖ ≤ Real.exp δ * δ * |R - S| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (neckJetLp δ hδ R q x) (neckJetLp δ hδ S q x),
    neckJetLp_ae δ hδ R q x, neckJetLp_ae δ hδ S q x] with z hz hR hS
  change ‖((neckJetLp δ hδ R q x - neckJetLp δ hδ S q x) :
    Lp BlockJet q (volume.restrict openStrip)) z‖ ≤ _
  rw [hz]
  change ‖neckJetLp δ hδ R q x z - neckJetLp δ hδ S q x z‖ ≤ _
  rw [hR, hS]
  have h := ((neckJetCoefficient δ R z - neckJetCoefficient δ S z).le_opNorm (x z)).trans
    (mul_le_mul_of_nonneg_right (norm_neckJetCoefficient_sub_le δ R S hδ z) (norm_nonneg _))
  exact h

/-- The completed inverse coordinates have the same uniform parameter control. -/
theorem norm_neckJetLpInverse_sub_le (R S : ℝ) :
    ‖neckJetLpInverse δ hδ R q - neckJetLpInverse δ hδ S q‖ ≤ δ * |R - S| := by
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro x
  apply Lp.norm_le_mul_norm_of_ae_le_mul
  filter_upwards [Lp.coeFn_sub (neckJetLpInverse δ hδ R q x) (neckJetLpInverse δ hδ S q x),
    neckJetLpInverse_ae δ hδ R q x, neckJetLpInverse_ae δ hδ S q x] with z hz hR hS
  change ‖((neckJetLpInverse δ hδ R q x - neckJetLpInverse δ hδ S q x) :
    Lp BlockJet q (volume.restrict openStrip)) z‖ ≤ _
  rw [hz]
  change ‖neckJetLpInverse δ hδ R q x z - neckJetLpInverse δ hδ S q x z‖ ≤ _
  rw [hR, hS]
  have h := ((neckJetInverseCoefficient δ R z -
      neckJetInverseCoefficient δ S z).le_opNorm (x z)).trans
    (mul_le_mul_of_nonneg_right (norm_neckJetInverseCoefficient_sub_le δ R S hδ z)
      (norm_nonneg _))
  exact h

/-- The actual norm-coordinate operators are norm-continuous in the neck parameter. -/
theorem continuous_neckJetLp : Continuous (fun R : ℝ ↦ neckJetLp δ hδ R q) := by
  have hLip : LipschitzWith ⟨Real.exp δ * δ, by positivity⟩
      (fun R : ℝ ↦ neckJetLp δ hδ R q) := by
    apply LipschitzWith.of_dist_le_mul
    intro R S
    simp only [dist_eq_norm, Real.norm_eq_abs]
    exact norm_neckJetLp_sub_le δ hδ q R S
  exact hLip.continuous

/-- In particular, every fixed raw jet field has continuous actual source coordinates. -/
theorem continuous_neckJetLp_apply (x : Lp BlockJet q (volume.restrict openStrip)) :
    Continuous (fun R : ℝ ↦ neckJetLp δ hδ R q x) :=
  (continuous_neckJetLp δ hδ q).clm_apply continuous_const

/-- The actual inverse norm-coordinate operators are norm-continuous as well. -/
theorem continuous_neckJetLpInverse :
    Continuous (fun R : ℝ ↦ neckJetLpInverse δ hδ R q) := by
  have hLip : LipschitzWith ⟨δ, hδ⟩ (fun R : ℝ ↦ neckJetLpInverse δ hδ R q) := by
    apply LipschitzWith.of_dist_le_mul
    intro R S
    simp only [dist_eq_norm, Real.norm_eq_abs]
    exact norm_neckJetLpInverse_sub_le δ hδ q R S
  exact hLip.continuous

/-- Inverse coordinates are continuous on every fixed completed jet field. -/
theorem continuous_neckJetLpInverse_apply (x : Lp BlockJet q (volume.restrict openStrip)) :
    Continuous (fun R : ℝ ↦ neckJetLpInverse δ hδ R q x) :=
  (continuous_neckJetLpInverse δ hδ q).clm_apply continuous_const

end Completed

end JainFirst.Native.BlockG2
