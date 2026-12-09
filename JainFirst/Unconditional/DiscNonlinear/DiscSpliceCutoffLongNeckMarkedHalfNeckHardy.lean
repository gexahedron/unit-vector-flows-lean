module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.MeasureTheory.Function.LpSeminorm.SMul
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring
import TauCeti.MeasureTheory.Group.Integral
import TauCeti.MeasureTheory.Integral.SchurTest

/-! The finite anchored exponential Hardy estimate used on either signed
half of the original middle log neck. The centre value is subtracted;
no equality between a point sample and an angular average is asserted. -/

@[expose] public noncomputable section

open Filter Function MeasureTheory Set
open scoped ENNReal Interval

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1300000

private def halfNeckExp (s : ℝ) : ℝ :=
  Real.exp (-(1 / 2 : ℝ) * s)

private def halfNeckCausal (s : ℝ) : ℝ :=
  (Ici (0 : ℝ)).indicator halfNeckExp s

private theorem halfNeckExp_continuous : Continuous halfNeckExp :=
  Real.continuous_exp.comp (continuous_const.mul continuous_id)

private theorem halfNeckCausal_integrable : Integrable halfNeckCausal (volume : Measure ℝ) := by
  change Integrable ((Ici (0 : ℝ)).indicator halfNeckExp) (volume : Measure ℝ)
  exact (integrable_indicator_iff measurableSet_Ici).2
    (Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi
      (integrableOn_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num) 0))

private theorem halfNeckCausal_nonneg (s : ℝ) : 0 ≤ halfNeckCausal s := by
  by_cases hs : s ∈ Ici (0 : ℝ)
  · rw [halfNeckCausal,indicator_of_mem hs]
    exact Real.exp_nonneg _
  · simp only [halfNeckCausal,indicator_of_notMem hs,le_refl]

private theorem halfNeckCausal_integral : (∫ s : ℝ, halfNeckCausal s) = 2 := by
  change (∫ s : ℝ, (Ici (0 : ℝ)).indicator halfNeckExp s) = 2
  rw [integral_indicator measurableSet_Ici,integral_Ici_eq_integral_Ioi]
  change (∫ s : ℝ in Ioi 0, Real.exp (-(1 / 2 : ℝ) * s)) = 2
  rw [integral_exp_mul_Ioi (a := -(1 / 2 : ℝ)) (by norm_num)]
  norm_num

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- On any literal finite interval `[0,T]`, the causal exponential kernel
has both Schur masses at most two. The proof uses the existing
Hölder-and-Tonelli Schur estimate, not a length-dependent Poincaré bound. -/
theorem eLpNorm_halfNeck_anchoredPrimitive_le
    [CompleteSpace E] {T : ℝ} (g : ℝ → E) (hg : IntegrableOn g (Icc 0 T)) :
    let μ := (volume : Measure ℝ).restrict (Icc 0 T)
    eLpNorm (fun x ↦ Real.exp (-(1 / 2 : ℝ) * x) • ∫ t in Icc 0 x, g t) 4 μ ≤
      2 * eLpNorm (fun x ↦ Real.exp (-(1 / 2 : ℝ) * x) • g x) 4 μ := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 T)
  let k (x t : ℝ) : ℝ≥0∞ := ENNReal.ofReal (halfNeckCausal (x-t))
  let G (t : ℝ) : E := halfNeckExp t • g t
  let P (x : ℝ) : E := halfNeckExp x • ∫ t in Icc 0 x, g t
  have hk₀ : Measurable halfNeckCausal :=
    halfNeckExp_continuous.measurable.indicator measurableSet_Ici
  have hk : Measurable (Function.uncurry k) :=
    ((hk₀.comp (measurable_fst.sub measurable_snd)).ennreal_ofReal : Measurable
      (fun z : ℝ × ℝ ↦ ENNReal.ofReal (halfNeckCausal (z.1-z.2))))
  have hG : AEStronglyMeasurable G μ :=
    halfNeckExp_continuous.aestronglyMeasurable.smul hg.aestronglyMeasurable
  have hP : AEStronglyMeasurable P μ :=
    (halfNeckExp_continuous.continuousOn.smul
      (intervalIntegral.continuousOn_primitive_Icc hg)).aestronglyMeasurable measurableSet_Icc
  have hK0 : 0 ≤ᵐ[(volume : Measure ℝ)] halfNeckCausal :=
    Eventually.of_forall halfNeckCausal_nonneg
  have hRow (x : ℝ) : ∫⁻ t, k x t ∂μ ≤ 2 := by
    calc
      ∫⁻ t, k x t ∂μ ≤ ∫⁻ t, k x t ∂(volume : Measure ℝ) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal (∫ t : ℝ, halfNeckCausal t) :=
        TauCeti.lintegral_ofReal_sub_left_eq_ofReal_integral halfNeckCausal_integrable hK0 x
      _ = 2 := by norm_num [halfNeckCausal_integral]
  have hCol (t : ℝ) : ∫⁻ x, k x t ∂μ ≤ 2 := by
    calc
      ∫⁻ x, k x t ∂μ ≤ ∫⁻ x, k x t ∂(volume : Measure ℝ) :=
        lintegral_mono' Measure.restrict_le_self le_rfl
      _ = ENNReal.ofReal (∫ x : ℝ, halfNeckCausal x) :=
        TauCeti.lintegral_ofReal_sub_right_eq_ofReal_integral halfNeckCausal_integrable hK0 t
      _ = 2 := by norm_num [halfNeckCausal_integral]
  have hMajor : ∀ᵐ x ∂μ, ‖P x‖ₑ ≤ ∫⁻ t, k x t * ‖G t‖ₑ ∂μ := by
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc]
      with x (hx : x ∈ Icc 0 T)
    calc
      ‖P x‖ₑ = ‖∫ t in Icc 0 x, halfNeckExp x • g t‖ₑ := by
        change ‖halfNeckExp x • (∫ t in Icc 0 x, g t)‖ₑ = _
        rw [MeasureTheory.integral_smul]
      _ ≤ ∫⁻ t in Icc 0 x, ‖halfNeckExp x • g t‖ₑ :=
        eNorm_integral_le_lintegral_eNorm _
      _ = ∫⁻ t in Icc 0 x, k x t * ‖G t‖ₑ := by
        refine setLIntegral_congr_fun measurableSet_Icc (fun t ht ↦ ?_)
        have ht' : x-t ∈ Ici (0 : ℝ) := sub_nonneg.mpr ht.2
        have hExp : halfNeckExp (x-t) * halfNeckExp t = halfNeckExp x := by
          unfold halfNeckExp
          rw [← Real.exp_add]
          congr 1
          ring
        change ‖halfNeckExp x • g t‖ₑ =
          ENNReal.ofReal (halfNeckCausal (x-t)) * ‖halfNeckExp t • g t‖ₑ
        have hN (s : ℝ) : ‖halfNeckExp s‖ₑ = ENNReal.ofReal (halfNeckExp s) :=
          Real.eNorm_eq_ofReal (Real.exp_nonneg _)
        have hNonneg : 0 ≤ halfNeckExp (x-t) := Real.exp_nonneg _
        rw [halfNeckCausal,indicator_of_mem ht',eNorm_smul,eNorm_smul,
          hN x,hN t,← mul_assoc,← ENNReal.ofReal_mul hNonneg,hExp]
      _ ≤ ∫⁻ t, k x t * ‖G t‖ₑ ∂μ :=
        lintegral_mono_set (Icc_subset_Icc_right hx.2)
  have hc : (2 : ℝ≥0∞) ^ (1-(4 : ℝ≥0∞).toReal⁻¹) *
      (2 : ℝ≥0∞) ^ (4 : ℝ≥0∞).toReal⁻¹ = 2 := by
    rw [show (1-(4 : ℝ≥0∞).toReal⁻¹) = (3/4 : ℝ) by norm_num,
      show (4 : ℝ≥0∞).toReal⁻¹ = (1/4 : ℝ) by norm_num,
      ← ENNReal.rpow_add_of_nonneg (3/4 : ℝ) (1/4 : ℝ) (by norm_num) (by norm_num),
      show (3/4 : ℝ) + 1/4 = 1 by norm_num, ENNReal.rpow_one]
  have hSchur := TauCeti.eLpNorm_lintegral_mul_le (μ := μ) (ν := μ)
    (k := k) (p := 4) (g := fun y ↦ ‖G y‖ₑ) hk.aemeasurable hG.eNorm
    (by norm_num) (Eventually.of_forall hRow) (Eventually.of_forall hCol)
  rw [hc,eLpNorm_eNorm G hG] at hSchur
  have hDom : eLpNorm P 4 μ ≤ eLpNorm (fun x ↦ ∫⁻ t, k x t * ‖G t‖ₑ ∂μ) 4 μ :=
    eLpNorm_mono_eNorm_ae hP (by simpa only [eNorm_eq_self] using hMajor)
  exact hDom.trans hSchur

/-- Apply the exact primitive to either real radial half. The derivative
sign is handled by the actual parametrization `x ↦ σ*x`; no equality of
the radial split with the Cartesian arm partition is needed. -/
theorem eLpNorm_halfNeck_signedAnchor_le
    [CompleteSpace E] {T : ℝ} (hT : 0 ≤ T) (m g : ℝ → E)
    (hm : ContinuousOn m (Icc (-T) T)) (hg : ContinuousOn g (Icc (-T) T))
    (hd : ∀ x ∈ Ioo (-T) T, HasDerivAt m (g x) x)
    {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    let μ := (volume : Measure ℝ).restrict (Icc 0 T)
    eLpNorm (fun x ↦ Real.exp (-(1 / 2 : ℝ) * x) • (m (σ*x) - m 0)) 4 μ ≤
      2 * eLpNorm (fun x ↦ Real.exp (-(1 / 2 : ℝ) * x) • g (σ*x)) 4 μ := by
  let μ := (volume : Measure ℝ).restrict (Icc 0 T)
  let s (x : ℝ) := σ*x
  let gσ (x : ℝ) := σ • g (s x)
  have hc : Continuous s := continuous_const.mul continuous_id
  have hClosed : MapsTo s (Icc 0 T) (Icc (-T) T) := by
    intro x hx
    rcases hx with ⟨hl,hu⟩
    change -T ≤ σ*x ∧ σ*x ≤ T
    rcases hσ with rfl|rfl <;> constructor <;> linarith
  have hOpen : MapsTo s (Ioo 0 T) (Ioo (-T) T) := by
    intro x hx
    rcases hx with ⟨hl,hu⟩
    change -T < σ*x ∧ σ*x < T
    rcases hσ with rfl|rfl <;> constructor <;> linarith
  have hsDerivative (x : ℝ) : HasDerivAt s σ x := by
    exact hasDerivAt_const_mul σ
  have hgc : ContinuousOn gσ (Icc 0 T) :=
    (hg.comp hc.continuousOn hClosed).const_smul σ
  have hRepr (x : ℝ) (hx : x ∈ Icc 0 T) :
      (∫ t in Icc 0 x, gσ t) = m (s x) - m 0 := by
    have hsub : Icc (0 : ℝ) x ⊆ Icc 0 T := Icc_subset_Icc_right hx.2
    rw [integral_Icc_eq_integral_Ioc,← intervalIntegral.integral_of_le hx.1]
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx.1
      ((hm.comp hc.continuousOn hClosed).mono hsub)
      (fun t ht ↦ (hd _ (hOpen ⟨ht.1,ht.2.trans_le hx.2⟩)).scomp t (hsDerivative t))
      ((hgc.mono hsub).intervalIntegrable_of_Icc hx.1)
    simpa only [Function.comp_apply,s,mul_zero] using hFTC
  have hLift :
      eLpNorm (fun x ↦ halfNeckExp x • (m (s x)-m 0)) 4 μ =
        eLpNorm (fun x ↦ halfNeckExp x • ∫ t in Icc 0 x, gσ t) 4 μ := by
    apply eLpNorm_congr_ae
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Icc]
      with x (hx : x ∈ Icc 0 T)
    rw [hRepr x hx]
  have hInput : (fun x ↦ halfNeckExp x • gσ x) = σ • (fun x ↦ halfNeckExp x • g (s x)) := by
    funext x
    simp only [gσ,Pi.smul_apply,smul_smul,mul_comm]
  have hσNorm : ‖σ‖ₑ = 1 := by rcases hσ with rfl|rfl <;> simp
  change eLpNorm (fun x ↦ halfNeckExp x • (m (s x)-m 0)) 4 μ ≤
    2 * eLpNorm (fun x ↦ halfNeckExp x • g (s x)) 4 μ
  rw [hLift]
  have hp := eLpNorm_halfNeck_anchoredPrimitive_le gσ (hgc.integrableOn_compact isCompact_Icc)
  change eLpNorm (fun x ↦ halfNeckExp x • ∫ t in Icc 0 x, gσ t) 4 μ ≤
    2 * eLpNorm (fun x ↦ halfNeckExp x • gσ x) 4 μ at hp
  rw [hInput,eLpNorm_const_smul,hσNorm,one_mul] at hp
  exact hp

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.eLpNorm_halfNeck_anchoredPrimitive_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.eLpNorm_halfNeck_anchoredPrimitive_le

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.eLpNorm_halfNeck_signedAnchor_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.eLpNorm_halfNeck_signedAnchor_le
