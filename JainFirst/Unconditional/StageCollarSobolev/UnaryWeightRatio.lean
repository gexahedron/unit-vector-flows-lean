module

public import JainFirst.Unconditional.StageCollarSobolev.UnaryWeight
public import JainFirst.Pairwise.ScalarGaugeCompletion

/-! The exact change between the native polygon source weight and the
literal weighted strip jet, as a real bounded invertible multiplier of
each raw component. This does not differentiate the multiplier: it
reweights the already formed jet. -/

@[expose] public noncomputable section

open Filter MeasureTheory
open scoped ENNReal

namespace JainFirst.Unconditional.StageCollarSobolev

open JainFirst.Simplification13

set_option autoImplicit false
set_option quotPrecheck false
set_option Elab.async false

def unaryWeightRatio (δ : ℝ) (p : ℝ × ℝ) : ℝ :=
  Real.exp (δ * (normalizedUnaryLength p.1 - |p.1|))

theorem unaryWeightRatio_continuous (δ : ℝ) : Continuous (unaryWeightRatio δ) :=
  Real.continuous_exp.comp (continuous_const.mul
    ((normalizedUnaryLength_smooth.continuous.comp continuous_fst).sub continuous_fst.abs))

theorem unaryWeightRatio_pos (δ : ℝ) (p : ℝ × ℝ) : 0 < unaryWeightRatio δ p := Real.exp_pos _

theorem unaryWeightRatio_bounds {δ : ℝ} (hδ : 0 ≤ δ) (p : ℝ × ℝ) :
    Real.exp (-(2 * δ)) ≤ unaryWeightRatio δ p ∧ unaryWeightRatio δ p ≤ 1 := by
  obtain ⟨hl,hu⟩ := normalizedUnaryLength_bounds p.1
  constructor
  · apply Real.exp_le_exp.mpr
    have hh := mul_le_mul_of_nonneg_left (sub_le_sub_right hl |p.1|) hδ
    linarith
  · rw [← Real.exp_zero]
    exact Real.exp_le_exp.mpr (mul_nonpos_of_nonneg_of_nonpos hδ (sub_nonpos.mpr hu))

theorem unaryWeightRatio_raw (δ : ℝ) (p : ℝ × ℝ) :
    unaryWeightRatio δ p * Real.exp (δ * |p.1|) =
      Real.exp (δ * normalizedUnaryLength p.1) := by
  rw [unaryWeightRatio, ← Real.exp_add]
  congr 1
  ring

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]

local notation "ν" => ((volume : Measure (ℝ × ℝ)).restrict Floer.openStrip)

private theorem unaryScalarMultiplier_memLp {k : ℝ × ℝ → ℝ}
    (hk : Continuous k) {C : ℝ} (hC : ∀ z, |k z| ≤ C) :
    MemLp (fun z ↦ k z • ContinuousLinearMap.id ℝ V) ∞ ν := by
  have hc : Continuous (fun z ↦ k z • ContinuousLinearMap.id ℝ V) :=
    hk.smul continuous_const
  refine memLp_top_of_bound hc.aestronglyMeasurable C (Eventually.of_forall fun z ↦ ?_)
  change ‖k z • ContinuousLinearMap.id ℝ V‖ ≤ C
  rw [norm_smul, Real.norm_eq_abs]
  exact (mul_le_of_le_one_right (abs_nonneg _) (ContinuousLinearMap.norm_id_le (𝕜 := ℝ) (E := V))).trans
    (hC z)

theorem unaryWeightRatio_field {δ : ℝ} (hδ : 0 ≤ δ) :
    MemLp (fun z ↦ unaryWeightRatio δ z • ContinuousLinearMap.id ℝ V) ∞ ν :=
  unaryScalarMultiplier_memLp (unaryWeightRatio_continuous δ) fun z ↦
    (abs_of_pos (unaryWeightRatio_pos δ z)).symm ▸ (unaryWeightRatio_bounds hδ z).2

theorem unaryWeightRatio_invField {δ : ℝ} (hδ : 0 ≤ δ) :
    MemLp (fun z ↦ (unaryWeightRatio δ z)⁻¹ • ContinuousLinearMap.id ℝ V) ∞ ν := by
  apply unaryScalarMultiplier_memLp ((unaryWeightRatio_continuous δ).inv₀
    (fun z ↦ (unaryWeightRatio_pos δ z).ne')) (C := (Real.exp (-(2 * δ)))⁻¹)
  intro z
  change |(unaryWeightRatio δ z)⁻¹| ≤ (Real.exp (-(2 * δ)))⁻¹
  rw [abs_of_pos (inv_pos.mpr (unaryWeightRatio_pos δ z))]
  exact (inv_le_inv₀ (unaryWeightRatio_pos δ z) (Real.exp_pos _)).2
    (unaryWeightRatio_bounds hδ z).1

def unaryWeightRatioLpEquiv {δ : ℝ} (hδ : 0 ≤ δ) (p : ℝ≥0∞) [Fact (1 ≤ p)] :
    Lp V p ν ≃L[ℝ] Lp V p ν :=
  fieldMultiplyEquiv (unaryWeightRatio_field hδ) (unaryWeightRatio_invField hδ)
    (fun z v ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul]
      rw [inv_mul_cancel₀ (unaryWeightRatio_pos δ z).ne', one_smul])
    (fun z v ↦ by
      simp only [smul_apply, ContinuousLinearMap.id_apply, smul_smul]
      rw [mul_inv_cancel₀ (unaryWeightRatio_pos δ z).ne', one_smul])

theorem unaryWeightRatioLpEquiv_ae {δ : ℝ} (hδ : 0 ≤ δ) (p : ℝ≥0∞) [Fact (1 ≤ p)]
    (v : Lp V p ν) :
    unaryWeightRatioLpEquiv hδ p v =ᵐ[ν] fun z ↦ unaryWeightRatio δ z • v z := by
  simpa only [unaryWeightRatioLpEquiv, fieldMultiplyEquiv,
    ContinuousLinearEquiv.equivOfInverse_apply, smul_apply,
    ContinuousLinearMap.id_apply] using (fieldMultiply_ae (unaryWeightRatio_field hδ) v)

end JainFirst.Unconditional.StageCollarSobolev

/-- info: 'JainFirst.Unconditional.StageCollarSobolev.unaryWeightRatioLpEquiv_ae' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageCollarSobolev.unaryWeightRatioLpEquiv_ae
