module

public import JainFirst.BubbleHalfAnnulusEnergy
public import JainFirst.LagrangianBoundaryEnergy
import all TauCeti.Geometry.Symplectic.JHolomorphic.Energy.Neck
import all TauCeti.Analysis.Calculus.FDeriv.CircleMap

/-!
# Image control on closed boundary annuli

The arc-and-ray estimate is proved within the closed upper half-plane,
including both real boundary rays. Its constants do not depend on the
ratio of the two radii. Thus the usual weighted derivative estimate on
a long boundary neck controls its entire image, rather than only each
separate half-circle.
-/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti
open scoped Real RealInnerProductSpace Topology

namespace JainFirst.StripCompactness

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  {u : ℂ → V} {z₀ : ℂ}

/-- Weighted control of the actual tangential derivative on a real
boundary ray gives an image bound independent of the logarithmic length
of that ray. No estimate at interior points is required here. -/
theorem boundaryRay_norm_sub_le_of_weighted_derivative_bound
    {K α β γ s t : ℝ} (hK : 0 ≤ K) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 < γ) (hs : 0 < s) (hst : s ≤ t) (hz₀ : z₀.im = 0)
    (hdiff : ∀ ρ ∈ Icc s t,
      DifferentiableWithinAt ℝ u boundaryHalfPlane (z₀ + (ρ : ℂ)))
    (hd : ∀ ρ ∈ Icc s t,
      ‖fderivWithin ℝ u boundaryHalfPlane (z₀ + (ρ : ℂ)) 1‖ ≤
        K * ((α / ρ) ^ γ + (ρ * β) ^ γ) / ρ) :
    ‖u (z₀ + (t : ℂ)) - u (z₀ + (s : ℂ))‖ ≤
      K * ((α / s) ^ γ + (t * β) ^ γ) / γ := by
  apply TauCeti.SymplecticForm.norm_sub_le_of_norm_deriv_le
    (φ' := fun ρ ↦ fderivWithin ℝ u boundaryHalfPlane (z₀ + (ρ : ℂ)) 1)
    hK hα hβ hγ hs hst
  · intro ρ hρ
    have hmap : HasDerivAt (fun r : ℝ ↦ z₀ + (r : ℂ)) 1 ρ := by
      simpa using Complex.ofRealCLM.hasDerivAt.const_add z₀
    exact (hdiff ρ hρ).hasFDerivWithinAt.comp_hasDerivAt ρ hmap
      (Eventually.of_forall fun r ↦ by simp [boundaryHalfPlane, hz₀])
  · exact hd

private theorem halfAnnulus_circleMap_im_nonneg
    (hz₀ : z₀.im = 0) {r θ : ℝ} (hr : 0 ≤ r) (hθ : θ ∈ Icc 0 π) :
    0 ≤ (circleMap z₀ r θ).im := by
  simpa [circleMap, hz₀] using
    mul_nonneg hr (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)

private theorem halfAnnulus_ray_norm_sub_le
    {K α β γ s t θ : ℝ} (hK : 0 ≤ K) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 < γ) (hs : 0 < s) (hst : s ≤ t) (hz₀ : z₀.im = 0)
    (hθ : θ ∈ Icc 0 π)
    (hdiff : ∀ z, 0 ≤ z.im → s ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ t →
      DifferentiableWithinAt ℝ u boundaryHalfPlane z)
    (hd : ∀ z, 0 ≤ z.im → s ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ t →
      ‖fderivWithin ℝ u boundaryHalfPlane z‖ ≤
        K * ((α / ‖z - z₀‖) ^ γ + (‖z - z₀‖ * β) ^ γ) / ‖z - z₀‖) :
    ‖u (circleMap z₀ t θ) - u (circleMap z₀ s θ)‖ ≤
      K * ((α / s) ^ γ + (t * β) ^ γ) / γ := by
  apply TauCeti.SymplecticForm.norm_sub_le_of_norm_deriv_le
    (φ' := fun ρ ↦ fderivWithin ℝ u boundaryHalfPlane (circleMap z₀ ρ θ) (exp (θ * I)))
    hK hα hβ hγ hs hst
  · intro ρ hρ
    have hρpos : 0 < ρ := hs.trans_le hρ.1
    have hnorm : ‖circleMap z₀ ρ θ - z₀‖ = ρ := norm_circleMap_sub_center _ hρpos.le θ
    have hdiff' := hdiff (circleMap z₀ ρ θ)
      (halfAnnulus_circleMap_im_nonneg hz₀ hρpos.le hθ)
      (by rw [hnorm]; exact hρ.1) (by rw [hnorm]; exact hρ.2)
    exact hdiff'.hasFDerivWithinAt.comp_hasDerivAt ρ
      (hasDerivAt_circleMap_radius z₀ ρ θ)
      ((eventually_gt_nhds hρpos).mono fun r hr ↦
        halfAnnulus_circleMap_im_nonneg hz₀ hr.le hθ)
  · intro ρ hρ
    have hρpos : 0 < ρ := hs.trans_le hρ.1
    have hnorm : ‖circleMap z₀ ρ θ - z₀‖ = ρ := norm_circleMap_sub_center _ hρpos.le θ
    calc
      _ ≤ ‖fderivWithin ℝ u boundaryHalfPlane (circleMap z₀ ρ θ)‖ * ‖exp (θ * I)‖ :=
        ContinuousLinearMap.le_opNorm _ _
      _ ≤ _ := by
        rw [norm_exp_ofReal_mul_I, mul_one]
        simpa only [hnorm] using hd (circleMap z₀ ρ θ)
          (halfAnnulus_circleMap_im_nonneg hz₀ hρpos.le hθ)
          (by rw [hnorm]; exact hρ.1) (by rw [hnorm]; exact hρ.2)

/-- A weighted derivative bound controls every two points of a closed
half-annulus by an arc and a ray. All derivatives at the real boundary
are the original within derivatives. -/
theorem halfAnnulus_norm_sub_le_of_weighted_derivative_bound
    {K α β γ r₁ r₂ : ℝ} (hK : 0 ≤ K) (hα : 0 ≤ α) (hβ : 0 ≤ β)
    (hγ : 0 < γ) (hr₁ : 0 < r₁) (hz₀ : z₀.im = 0)
    (hdiff : ∀ z, 0 ≤ z.im → r₁ ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ r₂ →
      DifferentiableWithinAt ℝ u boundaryHalfPlane z)
    (hd : ∀ z, 0 ≤ z.im → r₁ ≤ ‖z - z₀‖ → ‖z - z₀‖ ≤ r₂ →
      ‖fderivWithin ℝ u boundaryHalfPlane z‖ ≤
        K * ((α / ‖z - z₀‖) ^ γ + (‖z - z₀‖ * β) ^ γ) / ‖z - z₀‖)
    {w₁ w₂ : ℂ}
    (hw₁ : 0 ≤ w₁.im ∧ r₁ ≤ ‖w₁ - z₀‖ ∧ ‖w₁ - z₀‖ ≤ r₂)
    (hw₂ : 0 ≤ w₂.im ∧ r₁ ≤ ‖w₂ - z₀‖ ∧ ‖w₂ - z₀‖ ≤ r₂) :
    ‖u w₁ - u w₂‖ ≤ K * (π + 1 / γ) *
      ((α / r₁) ^ γ + (r₂ * β) ^ γ) := by
  wlog hle : ‖w₁ - z₀‖ ≤ ‖w₂ - z₀‖ generalizing w₁ w₂
  · rw [norm_sub_rev]
    exact this hw₂ hw₁ (le_of_not_ge hle)
  have hρ₁ : 0 < ‖w₁ - z₀‖ := hr₁.trans_le hw₁.2.1
  have hQ {ρ ρ' : ℝ} (hρ : r₁ ≤ ρ) (hρ' : ρ' ≤ r₂) (hρ'0 : 0 ≤ ρ') :
      (α / ρ) ^ γ + (ρ' * β) ^ γ ≤ (α / r₁) ^ γ + (r₂ * β) ^ γ := by
    gcongr
    exact div_nonneg hα (hr₁.le.trans hρ)
  have hQs : 0 ≤ (α / r₁) ^ γ + (r₂ * β) ^ γ := by
    apply add_nonneg
    · exact Real.rpow_nonneg (div_nonneg hα hr₁.le) _
    · exact Real.rpow_nonneg (mul_nonneg (by linarith [hw₁.2.1, hw₁.2.2]) hβ) _
  have hArg (w : ℂ) (hw : 0 ≤ w.im) : arg (w - z₀) ∈ Icc 0 π :=
    ⟨arg_nonneg_iff.2 (by simpa [hz₀] using hw), arg_le_pi _⟩
  have hcmem (θ : ℝ) (hθ : θ ∈ Icc 0 π) :
      0 ≤ (circleMap z₀ ‖w₁ - z₀‖ θ).im :=
    halfAnnulus_circleMap_im_nonneg hz₀ hρ₁.le hθ
  have harc := TauCeti.norm_sub_circleMap_le_pi_mul
    (s := boundaryHalfPlane) (T := Icc 0 π) (z₀ := z₀) (u := u)
    (ρ := ‖w₁ - z₀‖)
    (M := K * ((α / r₁) ^ γ + (r₂ * β) ^ γ) / ‖w₁ - z₀‖)
    (convex_Icc 0 π) hρ₁.le hcmem
    (fun θ hθ ↦ hdiff _ (hcmem θ hθ)
      (by rw [norm_circleMap_sub_center _ hρ₁.le]; exact hw₁.2.1)
      (by rw [norm_circleMap_sub_center _ hρ₁.le]; exact hw₁.2.2))
    (fun θ hθ ↦ by
      refine (hd _ (hcmem θ hθ) ?_ ?_).trans ?_ <;>
        rw [norm_circleMap_sub_center _ hρ₁.le]
      · exact hw₁.2.1
      · exact hw₁.2.2
      · exact div_le_div_of_nonneg_right
          (mul_le_mul_of_nonneg_left (hQ hw₁.2.1 hw₁.2.2 hρ₁.le) hK) hρ₁.le)
    (hArg w₁ hw₁.1) (hArg w₂ hw₂.1) (by
      rw [Real.norm_eq_abs, abs_le]
      have h₁ := hArg w₁ hw₁.1
      have h₂ := hArg w₂ hw₂.1
      constructor <;> linarith [h₁.1, h₁.2, h₂.1, h₂.2])
  have hrad := (halfAnnulus_ray_norm_sub_le hK hα hβ hγ hρ₁ hle hz₀ (hArg w₂ hw₂.1)
    (fun z hz hs ht ↦ hdiff z hz (hw₁.2.1.trans hs) (ht.trans hw₂.2.2))
    (fun z hz hs ht ↦ hd z hz (hw₁.2.1.trans hs) (ht.trans hw₂.2.2))).trans
      (div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (hQ hw₁.2.1 hw₂.2.2 (norm_nonneg _)) hK) hγ.le)
  rw [circleMap_norm_sub_arg_sub z₀ w₁] at harc
  rw [circleMap_norm_sub_arg_sub z₀ w₂] at hrad
  calc
    ‖u w₁ - u w₂‖ ≤
        ‖u w₁ - u (circleMap z₀ ‖w₁ - z₀‖ (arg (w₂ - z₀)))‖ +
          ‖u (circleMap z₀ ‖w₁ - z₀‖ (arg (w₂ - z₀))) - u w₂‖ :=
      norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ π * ‖w₁ - z₀‖ *
        (K * ((α / r₁) ^ γ + (r₂ * β) ^ γ) / ‖w₁ - z₀‖) +
          K * ((α / r₁) ^ γ + (r₂ * β) ^ γ) / γ := by
      rw [norm_sub_rev (u w₁), norm_sub_rev _ (u w₂)]
      exact add_le_add harc hrad
    _ = _ := by field_simp

end JainFirst.StripCompactness
