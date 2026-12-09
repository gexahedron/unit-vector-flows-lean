module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckNativeTest

/-! On its exact physical support, the native test compares the actual
principal and scaled zeroth slots to the frozen principal. This is in
the same original L4 target, with no change of chart, norm, or weight. -/

@[expose] public noncomputable section

open Function MeasureTheory Set
open scoped ENNReal

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1150000

local notation "Point" => ℝ × ℝ
local notation "qD" => ENNReal.ofReal (4 / 3)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance : Fact ((1 : ℝ≥0∞) ≤ qD) := ⟨by
  rw [← ENNReal.ofReal_one]
  exact ENNReal.ofReal_le_ofReal (by norm_num)⟩
local instance : (qD).HolderConjugate 4 := by
  rw [ENNReal.holderConjugate_iff,show (4 : ℝ≥0∞) = ENNReal.ofReal 4 by norm_num,
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4 / 3),
    ← ENNReal.ofReal_inv_of_pos (by norm_num : (0 : ℝ) < 4),
    ← ENNReal.ofReal_add (by norm_num : (0 : ℝ) ≤ (4 / 3)⁻¹)
      (by norm_num : (0 : ℝ) ≤ (4 : ℝ)⁻¹)]
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem discNeckOriginalTargetTest_norm_le
    (μ : Measure Point) (L : Lp (E →L[ℝ] ℝ) qD μ) :
    ‖discNeckOriginalTargetTest μ L‖ ≤ ‖L‖ := by
  let H := (NormedSpace.inclusionInDoubleDual ℝ E).flip
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro y
  have hH : ‖H‖ ≤ 1 := by
    dsimp only [H]
    rw [ContinuousLinearMap.opNorm_flip]
    exact NormedSpace.inclusionInDoubleDual_norm_le ℝ E
  let v : Lp ℝ 1 μ := H.holder 1 L y
  have h₁ : ‖discNeckOriginalTargetTest μ L y‖ ≤ ‖v‖ := by
    rw [discNeckOriginalTargetTest,ContinuousLinearMap.lpPairing_eq_integral,L1.norm_eq_integral_norm]
    calc
      _ ≤ ∫ z, ‖H (L z) (y z)‖ ∂μ := norm_integral_le_integral_norm _
      _ = _ := integral_congr_ae ((H.coeFn_holder L y).symm.mono fun _ h ↦ congrArg norm h)
  exact h₁.trans ((ContinuousLinearMap.norm_holder_apply_apply_le H L y).trans
    ((mul_le_mul_of_nonneg_right (mul_le_of_le_one_left (norm_nonneg L) hH) (norm_nonneg y))))

private def frozenSlotMap (J₀ : E →L[ℝ] E) : (E × E × E) →L[ℝ] E :=
  (ContinuousLinearMap.fst ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E)) +
    J₀.comp ((ContinuousLinearMap.snd ℝ E E).comp (ContinuousLinearMap.snd ℝ E (E × E)))

/-- Compare the dual pairing of the literal measured row to the frozen
jets on the *same* annulus; both the true principal and scaled value
errors are measured in the W norms. -/
theorem discNeckOriginalTargetTest_perturbation_le
    (μ : Measure Point) {N : Set Point} (hN : MeasurableSet N)
    (L : Lp (E →L[ℝ] ℝ) qD μ) (f : Point → E →L[ℝ] ℝ)
    (hL : L =ᵐ[μ] N.indicator f)
    (x : Lp (E × E × E) 4 μ) (g : Lp E 4 μ)
    (J₀ : E →L[ℝ] E) (J Z : Point → E →L[ℝ] E)
    {η : ℝ} (hη : 0 ≤ η)
    (hSmall : ∀ z ∈ N, ‖J z - J₀‖ ≤ η ∧ ‖Z z‖ ≤ η)
    (hActual : ∀ᵐ z ∂μ, g z = (x z).2.1 + J z ((x z).2.2) + Z z ((x z).1)) :
    ‖discNeckOriginalTargetTest μ L g -
      (∫ z in N, f z ((x z).2.1 + J₀ ((x z).2.2)) ∂μ)‖ ≤
      ‖L‖ * (2 * η) * ‖x‖ := by
  let h := frozenSlotMap J₀
  let g₀ := h.compLpL 4 μ x
  let ℒ := discNeckOriginalTargetTest μ L
  let e := N.indicator (fun z ↦ g z - g₀ z)
  have hg : ∀ᵐ z ∂μ, g₀ z = (x z).2.1 + J₀ ((x z).2.2) :=
    (h.coeFn_compLpL x).mono fun _ hz ↦ hz
  have heMeas : AEStronglyMeasurable e μ :=
    ((Lp.aestronglyMeasurable g).sub (Lp.aestronglyMeasurable g₀)).indicator hN
  have he : ∀ᵐ z ∂μ, ‖e z‖ ≤ (2 * η) * ‖x z‖ := by
    filter_upwards [hActual,hg] with z hza hzg
    by_cases hz : z ∈ N
    · rw [show e z = g z - g₀ z from indicator_of_mem hz _,hza,hzg,
        discNeck_original_slot_difference]
      obtain ⟨hJ,hZ⟩ := hSmall z hz
      have h₁ : ‖(x z).1‖ ≤ ‖x z‖ := by rw [Prod.norm_def]; exact le_max_left _ _
      have h₂ : ‖(x z).2.2‖ ≤ ‖x z‖ := by
        rw [Prod.norm_def,Prod.norm_def]
        exact (le_max_right _ _).trans (le_max_right _ _)
      calc
        _ ≤ ‖(J z - J₀) ((x z).2.2)‖ + ‖Z z (x z).1‖ := norm_add_le _ _
        _ ≤ η * ‖x z‖ + η * ‖x z‖ :=
          add_le_add (((J z - J₀).le_opNorm _).trans (mul_le_mul hJ h₂ (norm_nonneg _) hη))
            (((Z z).le_opNorm _).trans (mul_le_mul hZ h₁ (norm_nonneg _) hη))
        _ = _ := by ring
    · rw [show e z = 0 from indicator_of_notMem hz _,norm_zero]
      positivity
  let heL := (Lp.memLp x).of_le_mul heMeas he
  let el := heL.toLp e
  have hen : ‖el‖ ≤ (2 * η) * ‖x‖ := by
    rw [Lp.norm_toLp,Lp.norm_def]
    have hI := eLpNorm_le_mul_eLpNorm_of_ae_le_mul heMeas he (4 : ℝ≥0∞)
    have htop : ENNReal.ofReal (2 * η) * eLpNorm (x : Point → E × E × E) 4 μ ≠ ⊤ := by
      finiteness
    exact (ENNReal.toReal_mono htop hI).trans_eq (by rw [ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)])
  have hE : (el : Point → E) =ᵐ[μ.restrict N] fun z ↦ g z - g₀ z := by
    filter_upwards [heL.coeFn_toLp.filter_mono (ae_mono Measure.restrict_le_self),ae_restrict_mem hN]
      with z hz hZ
    exact hz.trans (indicator_of_mem hZ _)
  have hLinear : ℒ (g - g₀) = ℒ el := by
    rw [discNeckOriginalTargetTest_apply μ hN L (g - g₀) f (fun z ↦ g z - g₀ z) hL
      (Lp.coeFn_sub g g₀),
      discNeckOriginalTargetTest_apply μ hN L el f el hL Filter.EventuallyEq.rfl]
    apply integral_congr_ae
    filter_upwards [hE] with z hz
    rw [hz]
  have hF : ℒ g₀ = ∫ z in N, f z ((x z).2.1 + J₀ ((x z).2.2)) ∂μ :=
    discNeckOriginalTargetTest_apply μ hN L g₀ f _ hL hg
  change ‖ℒ g - _‖ ≤ _
  rw [← hF,← map_sub,hLinear]
  exact (ℒ.le_opNorm el).trans ((mul_le_mul (discNeckOriginalTargetTest_norm_le μ L) hen
    (norm_nonneg _) (norm_nonneg _)).trans_eq (by ring))

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckOriginalTargetTest_perturbation_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.discNeckOriginalTargetTest_perturbation_le
