module

public import JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoffLongNeckFrozenPairing

/-! The same frozen test on a *closed* angular rectangle, requiring the
true derivatives only on the interior and the literal closed-boundary
values. This avoids assuming any smooth extension of the native strip or
of its Lagrangian traces outside the two edges. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set
open scoped ContDiff Interval Topology

namespace JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1300000

local notation "Point" => ℝ × ℝ
local notation "μs" => (volume : Measure ℝ).restrict (Ioc (0 : ℝ) 1)
def discNeckAngularClosedRectangle (H : ℝ) : Set Point :=
  Icc (0 : ℝ) 1 ×ˢ Icc (0 : ℝ) H

private theorem closed_neck_rectangle_integrable {H : ℝ}
    (f : Point → ℝ) (hf : ContinuousOn f (discNeckAngularClosedRectangle H)) :
    Integrable f ((μs).prod (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) H)))) := by
  rw [Measure.prod_restrict]
  exact (hf.integrableOn_compact (isCompact_Icc.prod isCompact_Icc)).mono_set
    (Set.prod_mono Ioc_subset_Icc_self Ioc_subset_Icc_self)

private theorem ae_open_angular (H : ℝ) : ∀ᵐ θ ∂((volume : Measure ℝ).restrict (Ioc (0 : ℝ) H)), θ ∈ Ioo 0 H := by
  rw [Measure.restrict_congr_set Ioo_ae_eq_Ioc.symm]
  exact ae_restrict_mem measurableSet_Ioo

/-- First-order cancellation on the actual closed angular rectangle.
The vertical endpoint term remains present for the original varying
boundary conditions. The proof never imports a boundary extension. -/
theorem longNeck_covector_pairing_with_angular_defect_of_within
    (R H : ℝ) (hH : 0 ≤ H)
    (v w ds dt : Point → ℝ)
    (hv : ContinuousOn v (discNeckAngularClosedRectangle H)) (hw : ContinuousOn w (discNeckAngularClosedRectangle H))
    (hds : ContinuousOn ds (discNeckAngularClosedRectangle H)) (hdt : ContinuousOn dt (discNeckAngularClosedRectangle H))
    (hS : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) H,
      HasDerivAt (fun x ↦ v (x,t)) (ds (s,t)) s)
    (hT : ∀ s ∈ Ioo (0 : ℝ) 1, ∀ t ∈ Ioo (0 : ℝ) H,
      HasDerivAt (fun y ↦ w (s,y)) (dt (s,t)) t)
    (β : ℝ → ℝ) (hβ : ContDiff ℝ 1 β) (hβ₀ : β 0 = 0) (hβ₁ : β 1 = 0) :
    (∫ z, β z.1 * (R⁻¹ * ds z + dt z) ∂(μs).prod (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) H)))) =
      -R⁻¹ * (∫ z, deriv β z.1 * v z ∂(μs).prod (((volume : Measure ℝ).restrict (Ioc (0 : ℝ) H)))) +
        ∫ s, β s * (w (s,H) - w (s,0)) ∂μs := by
  let F : Point → ℝ := fun z ↦ R⁻¹ * (β z.1 * ds z)
  let G : Point → ℝ := fun z ↦ β z.1 * dt z
  let K : Point → ℝ := fun z ↦ deriv β z.1 * v z
  have hF := closed_neck_rectangle_integrable F
    (continuousOn_const.mul ((hβ.continuous.comp continuous_fst).continuousOn.mul hds))
  have hG := closed_neck_rectangle_integrable G
    ((hβ.continuous.comp continuous_fst).continuousOn.mul hdt)
  have hK := closed_neck_rectangle_integrable K
    ((((hβ.continuous_deriv le_rfl).comp continuous_fst).continuousOn).mul hv)
  have hl : (fun z ↦ β z.1 * (R⁻¹ * ds z + dt z)) = (fun z ↦ F z + G z) := by
    funext z
    simp only [F,G]
    ring
  rw [hl,integral_add hF hG,integral_prod_symm F hF,integral_prod G hG,integral_prod_symm K hK]
  congr 1
  · rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [ae_open_angular H] with t ht
    change (∫ s, R⁻¹ * (β s * ds (s,t)) ∂μs) = -R⁻¹ * ∫ s, deriv β s * v (s,t) ∂μs
    rw [integral_const_mul]
    have hm : MapsTo (fun s : ℝ ↦ (s,t)) (Icc 0 1) (discNeckAngularClosedRectangle H) :=
      fun s hs ↦ ⟨hs,Ioo_subset_Icc_self ht⟩
    have hcm : Continuous (fun s : ℝ ↦ (s,t)) := continuous_id.prodMk continuous_const
    have hvs : ContinuousOn (fun s ↦ v (s,t)) (Icc 0 1) := hv.comp hcm.continuousOn hm
    have hds' : ContinuousOn (fun s ↦ ds (s,t)) (Icc 0 1) := hds.comp hcm.continuousOn hm
    rw [← intervalIntegral.integral_of_le zero_le_one, ← intervalIntegral.integral_of_le zero_le_one]
    have hIBP := intervalIntegral.integral_mul_deriv_eq_deriv_mul_of_hasDerivAt
      hβ.continuous.continuousOn (by simpa [uIcc_of_le zero_le_one] using hvs)
      (fun s _ ↦ (hβ.differentiable one_ne_zero s).hasDerivAt)
      (fun s hs ↦ hS s (by simpa [min_eq_left zero_le_one,max_eq_right zero_le_one] using hs) t ht)
      ((hβ.continuous_deriv le_rfl).intervalIntegrable 0 1) (hds'.intervalIntegrable_of_Icc zero_le_one)
    simp only [hβ₀,hβ₁,zero_mul,sub_self,zero_sub] at hIBP
    rw [hIBP]
    ring
  · apply integral_congr_ae
    filter_upwards [ae_open_angular 1] with s hs
    change (∫ t, β s * dt (s,t) ∂((volume : Measure ℝ).restrict (Ioc (0 : ℝ) H))) = β s * (w (s,H) - w (s,0))
    rw [integral_const_mul, ← intervalIntegral.integral_of_le hH]
    have hm : MapsTo (fun t : ℝ ↦ (s,t)) (Icc 0 H) (discNeckAngularClosedRectangle H) :=
      fun t ht ↦ ⟨Ioo_subset_Icc_self hs,ht⟩
    have hcm : Continuous (fun t : ℝ ↦ (s,t)) := continuous_const.prodMk continuous_id
    have hwt := hw.comp hcm.continuousOn hm
    have hdt' := hdt.comp hcm.continuousOn hm
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hH hwt (fun t ht ↦ hT s hs t ht)
      (hdt'.intervalIntegrable_of_Icc hH)]
    rfl

end JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff

/-- info: 'JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.longNeck_covector_pairing_with_angular_defect_of_within' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscNonlinear.DiscSpliceCutoff.longNeck_covector_pairing_with_angular_defect_of_within
