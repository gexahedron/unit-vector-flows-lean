module

public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Calculus.Deriv.Prod
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Function.LocallyIntegrable

/-! The real covector pairing for a frozen Cauchy–Riemann operator on a
long rectangular cylinder, after rescaling the longitudinal coordinate to
the unit interval. The angular boundary term is recorded explicitly.
For the frozen attaching plane it vanishes, while for moving actual
planes it is an error term that must still be estimated. -/

@[expose] public noncomputable section

open MeasureTheory Set
open scoped ContDiff Interval

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

local notation "Point" => ℝ × ℝ
local notation "ν" => (volume : Measure ℝ)
local notation "μs" => (ν).restrict (Ioc (0 : ℝ) 1)
local notation "μa" t => (ν).restrict (Ioc (0 : ℝ) t)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- First derivative in the normalized longitudinal coordinate. -/
def neckPartialS (u : Point → E) (z : Point) : E := fderiv ℝ u z (1,0)

/-- First derivative in the original angular coordinate. -/
def neckPartialTheta (u : Point → E) (z : Point) : E := fderiv ℝ u z (0,1)

private theorem hasDerivAt_neckPartialS (u : Point → E) (hu : ContDiff ℝ 1 u) (s t : ℝ) :
    HasDerivAt (fun x ↦ u (x,t)) (neckPartialS u (s,t)) s := by
  exact ((hu.differentiable one_ne_zero (s,t)).hasFDerivAt.comp_hasDerivAt s
    ((hasDerivAt_id s).prodMk (hasDerivAt_const s t)))

private theorem hasDerivAt_neckPartialTheta (u : Point → E) (hu : ContDiff ℝ 1 u) (s t : ℝ) :
    HasDerivAt (fun y ↦ u (s,y)) (neckPartialTheta u (s,t)) t := by
  exact ((hu.differentiable one_ne_zero (s,t)).hasFDerivAt.comp_hasDerivAt t
    ((hasDerivAt_const t s).prodMk (hasDerivAt_id t)))

private theorem continuous_neckPartialS (u : Point → E) (hu : ContDiff ℝ 1 u) :
    Continuous (neckPartialS u) :=
  (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem continuous_neckPartialTheta (u : Point → E) (hu : ContDiff ℝ 1 u) :
    Continuous (neckPartialTheta u) :=
  (hu.continuous_fderiv one_ne_zero).clm_apply continuous_const

private theorem neck_rectangle_integrable {H : ℝ}
    (f : Point → ℝ) (hf : Continuous f) : Integrable f ((μs).prod (μa H)) := by
  rw [Measure.prod_restrict]
  exact (hf.continuousOn.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

/-- Rescaling only the long coordinate multiplies its derivative by
R⁻¹, while leaving the actual angular boundary term. Keeping the two
terms separate avoids presupposing that the native moving traces
already annihilate the frozen covector. -/
theorem longNeck_covector_pairing_with_angular_defect
    (v w : Point → ℝ) (hv : ContDiff ℝ 1 v) (hw : ContDiff ℝ 1 w)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 1 β) (hβ₀ : β 0 = 0) (hβ₁ : β 1 = 0)
    (R H : ℝ) (hH : 0 ≤ H) :
    (∫ z, β z.1 * (R⁻¹ * neckPartialS v z + neckPartialTheta w z) ∂(μs).prod (μa H)) =
      -R⁻¹ * (∫ z, deriv β z.1 * v z ∂(μs).prod (μa H)) +
        ∫ s, β s * (w (s,H) - w (s,0)) ∂μs := by
  let F : Point → ℝ := fun z ↦ R⁻¹ * (β z.1 * neckPartialS v z)
  let G : Point → ℝ := fun z ↦ β z.1 * neckPartialTheta w z
  let K : Point → ℝ := fun z ↦ deriv β z.1 * v z
  have hF := neck_rectangle_integrable (H := H) F
    (continuous_const.mul ((hβ.continuous.comp continuous_fst).mul (continuous_neckPartialS v hv)))
  have hG := neck_rectangle_integrable (H := H) G
    ((hβ.continuous.comp continuous_fst).mul (continuous_neckPartialTheta w hw))
  have hK := neck_rectangle_integrable (H := H) K
    (((hβ.continuous_deriv le_rfl).comp continuous_fst).mul hv.continuous)
  have hl : (fun z ↦ β z.1 * (R⁻¹ * neckPartialS v z + neckPartialTheta w z)) =
      (fun z ↦ F z + G z) := by
    funext z
    simp only [F,G]
    ring
  rw [hl, integral_add hF hG, integral_prod_symm F hF,
    integral_prod G hG, integral_prod_symm K hK]
  congr 1
  · rw [← integral_const_mul]
    apply integral_congr_ae
    exact Filter.Eventually.of_forall fun t ↦ by
      change (∫ s, R⁻¹ * (β s * neckPartialS v (s,t)) ∂μs) =
        -R⁻¹ * ∫ s, deriv β s * v (s,t) ∂μs
      rw [integral_const_mul]
      have hvs : Continuous (fun s ↦ neckPartialS v (s,t)) :=
        (continuous_neckPartialS v hv).comp (continuous_id.prodMk continuous_const)
      have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul
        (fun s _ ↦ (hβ.differentiable one_ne_zero s).hasDerivAt)
        (fun s _ ↦ hasDerivAt_neckPartialS v hv s t)
        ((hβ.continuous_deriv le_rfl).intervalIntegrable 0 1) (hvs.intervalIntegrable 0 1)
      simp only [hβ₀,hβ₁,zero_mul,sub_self,zero_sub,
        intervalIntegral.integral_of_le zero_le_one] at hIBP
      rw [hIBP]
      ring
  · apply integral_congr_ae
    exact Filter.Eventually.of_forall fun s ↦ by
      change (∫ t, β s * neckPartialTheta w (s,t) ∂μa H) = β s * (w (s,H) - w (s,0))
      rw [integral_const_mul]
      have hwt : Continuous (fun t ↦ neckPartialTheta w (s,t)) :=
        (continuous_neckPartialTheta w hw).comp (continuous_const.prodMk continuous_id)
      have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt
        (fun t _ ↦ hasDerivAt_neckPartialTheta w hw s t) (hwt.intervalIntegrable 0 H)
      rw [intervalIntegral.integral_of_le hH] at hFTC
      rw [hFTC]

/-- The actual frozen Cauchy–Riemann test against an angularly constant
covector. The endpoint values lie in one fixed Lagrangian plane Λ and
the covector annihilates JΛ, not Λ. The latter distinction matters for
the surviving zero angular mode. -/
theorem longNeck_frozen_CauchyRiemann_covector_pairing
    (u : Point → E) (hu : ContDiff ℝ 1 u) (J : E →L[ℝ] E) (ℓ : E →L[ℝ] ℝ)
    (Λ : Submodule ℝ E) (hann : ∀ x ∈ Λ, ℓ (J x) = 0)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 1 β) (hβ₀ : β 0 = 0) (hβ₁ : β 1 = 0)
    (R H : ℝ) (hH : 0 ≤ H) (hTrace : ∀ s, u (s,0) ∈ Λ ∧ u (s,H) ∈ Λ) :
    (∫ z, β z.1 * ℓ (R⁻¹ • neckPartialS u z + J (neckPartialTheta u z))
      ∂(μs).prod (μa H)) =
      -R⁻¹ * (∫ z, deriv β z.1 * ℓ (u z) ∂(μs).prod (μa H)) := by
  let v : Point → ℝ := ℓ ∘ u
  let w : Point → ℝ := (ℓ.comp J) ∘ u
  have hv : ContDiff ℝ 1 v := (ℓ.contDiff (n := 1)).comp hu
  have hw : ContDiff ℝ 1 w := ((ℓ.comp J).contDiff (n := 1)).comp hu
  have hS (z : Point) : neckPartialS v z = ℓ (neckPartialS u z) := by
    rw [neckPartialS,neckPartialS]
    exact DFunLike.congr_fun
      ((ℓ.hasFDerivAt.comp z (hu.differentiable one_ne_zero z).hasFDerivAt).fderiv) (1,0)
  have hT (z : Point) : neckPartialTheta w z = ℓ (J (neckPartialTheta u z)) := by
    rw [neckPartialTheta,neckPartialTheta]
    exact DFunLike.congr_fun
      (((ℓ.comp J).hasFDerivAt.comp z (hu.differentiable one_ne_zero z).hasFDerivAt).fderiv) (0,1)
  have hEnd (s : ℝ) : β s * (w (s,H) - w (s,0)) = 0 := by
    change β s * (ℓ (J (u (s,H))) - ℓ (J (u (s,0)))) = 0
    rw [hann _ (hTrace s).2, hann _ (hTrace s).1, sub_self, mul_zero]
  simpa only [hS,hT,hEnd,integral_zero,add_zero,v,Function.comp_apply,map_add,map_smul,
    smul_eq_mul] using longNeck_covector_pairing_with_angular_defect
      v w hv hw β hβ hβ₀ hβ₁ R H hH

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.longNeck_covector_pairing_with_angular_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.longNeck_covector_pairing_with_angular_defect

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.longNeck_frozen_CauchyRiemann_covector_pairing' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.longNeck_frozen_CauchyRiemann_covector_pairing
