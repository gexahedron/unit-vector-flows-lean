module

public import JainFirst.CompactnessG3cHalfAnnulus
import JainFirst.CompactnessG3cBoundaryRemoval
import TauCeti.Analysis.Calculus.ContDiff.ContinuousAlternatingMap
import TauCeti.Analysis.Calculus.DifferentialForm.Regularity
import TauCeti.Analysis.Calculus.TangentCone.Basic
import TauCeti.Analysis.SpecialFunctions.Complex.CircleMap
import TauCeti.MeasureTheory.Integral.Bochner.Basic
import TauCeti.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.MeasureTheory.Measure.Haar.NormedSpace
import TauCeti.MeasureTheory.Measure.InterBall

/-!
# Relative actions on half-circles

A one-form that vanishes at the endpoints of the diameter bounds the action of a
half-circle by its angular energy. The estimate depends on the derivative of the
one-form along the arc. Stokes identifies differences of the actions with area
on half-annuli.
-/

public noncomputable section

open Complex Filter MeasureTheory Metric Set TauCeti
open scoped Interval Real Topology

namespace JainFirst

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

private theorem norm_integral_oneForm_le_of_zero_endpoint {a b B : ℝ} (hab : a ≤ b)
    {γ γ' : ℝ → V} {η : V → V [⋀^Fin 1]→L[ℝ] ℝ} {W : Set V}
    (hW : IsOpen W) (hη : ContDiffOn ℝ 1 η W) (hγW : MapsTo γ (Icc a b) W)
    (hγ : ContinuousOn γ (Icc a b)) (hγ' : ContinuousOn γ' (Icc a b))
    (hd : ∀ t ∈ Ioo a b, HasDerivAt γ (γ' t) t) (h0 : η (γ a) = 0)
    (hB : ∀ t ∈ Icc a b, ‖fderiv ℝ η (γ t)‖ ≤ B) :
    ‖∫ t in a..b, η (γ t) (fun _ ↦ γ' t)‖ ≤
      (B * (b - a)) * ∫ t in a..b, ‖γ' t‖ ^ 2 := by
  have hBa : 0 ≤ B := (norm_nonneg (fderiv ℝ η (γ a))).trans (hB a ⟨le_rfl, hab⟩)
  let D (t : ℝ) := fderiv ℝ η (γ t) (γ' t)
  have hD : ContinuousOn D (Icc a b) :=
    ((hη.continuousOn_fderiv_of_isOpen hW le_rfl).comp hγ hγW).clm_apply hγ'
  let length := ∫ t in a..b, ‖γ' t‖
  have hnorm := hγ'.norm.intervalIntegrable_of_Icc (μ := volume) hab
  have hηnorm (t : ℝ) (ht : t ∈ Icc a b) : ‖η (γ t)‖ ≤ B * length := by
    have hsub : Icc a t ⊆ Icc a b := Icc_subset_Icc_right ht.2
    have h₁ (s : ℝ) (hs : s ∈ Ioo a t) : HasDerivAt (η ∘ γ) (D s) s :=
      ((hη.contDiffAt (hW.mem_nhds (hγW ⟨hs.1.le, hs.2.le.trans ht.2⟩))).differentiableAt
        one_ne_zero).hasFDerivAt.comp_hasDerivAt s (hd s ⟨hs.1, hs.2.trans_le ht.2⟩)
    have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.1
      ((hη.continuousOn.comp hγ hγW).mono hsub) h₁
      ((hD.mono hsub).intervalIntegrable_of_Icc (μ := volume) ht.1)
    simp only [Function.comp_apply, h0, sub_zero] at hFTC
    rw [← hFTC]
    calc
      _ ≤ ∫ s in a..t, B * ‖γ' s‖ := by
        refine intervalIntegral.norm_integral_le_of_norm_le ht.1 (ae_of_all _ fun s hs ↦ ?_)
          ((hγ'.norm.const_mul B).mono hsub |>.intervalIntegrable_of_Icc ht.1)
        exact ((fderiv ℝ η (γ s)).le_opNorm _).trans
          (mul_le_mul_of_nonneg_right (hB s (hsub (Ioc_subset_Icc_self hs))) (norm_nonneg _))
      _ ≤ B * length := by
        rw [intervalIntegral.integral_const_mul]
        exact mul_le_mul_of_nonneg_left
          (intervalIntegral.integral_mono_interval le_rfl ht.1 ht.2
            (ae_of_all _ fun _ ↦ norm_nonneg _) hnorm) hBa
  have hsq : length ^ 2 ≤ (b - a) * ∫ t in a..b, ‖γ' t‖ ^ 2 := by
    simpa only [length, intervalIntegral.integral_of_le hab, Real.volume_real_Ioc,
      max_eq_left (sub_nonneg.mpr hab)] using
      TauCeti.MeasureTheory.sq_setIntegral_le_measureReal_mul_setIntegral_sq
        (fun t ↦ ‖γ' t‖) (Ioc a b) measure_Ioc_lt_top.ne
        ((hγ'.norm.pow 2).intervalIntegrable_of_Icc (μ := volume) hab).1
  calc
    _ ≤ ∫ t in a..b, (B * length) * ‖γ' t‖ := by
      apply intervalIntegral.norm_integral_le_of_norm_le hab
        (ae_of_all _ fun t ht ↦ ?_) (hnorm.const_mul _)
      have h := (η (γ t)).le_opNorm (fun _ ↦ γ' t)
      simp only [Fin.prod_univ_one] at h
      exact h.trans (mul_le_mul_of_nonneg_right (hηnorm t (Ioc_subset_Icc_self ht)) (norm_nonneg _))
    _ = B * length ^ 2 := by
      rw [intervalIntegral.integral_const_mul]
      change (B * length) * length = _
      ring
    _ ≤ _ := by
      rw [mul_assoc]
      exact mul_le_mul_of_nonneg_left hsq hBa

variable {x₀ : ℂ} {O : Set ℂ} {f : ℂ → V}
  {η : V → V [⋀^Fin 1]→L[ℝ] ℝ} {W : Set V}

local notation "H₀" => Set.ofPred (fun z : ℂ ↦ Complex.im x₀ ≤ Complex.im z)
local notation "Df" => fderivWithin ℝ f H₀

private theorem continuousOn_fderivWithin_halfPlane (hO : IsOpen O)
    (hf : ContDiffOn ℝ 2 f (H₀ ∩ O)) : ContinuousOn Df (H₀ ∩ O) := by
  refine (hf.continuousOn_fderivWithin ((uniqueDiffOn_setOfPred_le_im _).inter hO)
    (by norm_num)).congr ?_
  intro z hz
  exact (fderivWithin_inter (hO.mem_nhds hz.2)).symm

private theorem halfPlane_mem_nhds_of_im_lt {z : ℂ} (hz : x₀.im < z.im) :
    H₀ ∈ 𝓝 z :=
  mem_of_superset ((isOpen_lt continuous_const continuous_im).mem_nhds hz)
    (fun w (hw : x₀.im < w.im) ↦ hw.le)

/-- The action of an ambient one-form on an upper half-circle is bounded by the
angular energy when the form vanishes at the starting point. The coefficient
is the angle length times a bound for the derivative of the form along the arc. -/
theorem abs_relativeAction_upperHalfCircle_le
    {r B : ℝ} (hr : 0 < r) (hO : IsOpen O) (hW : IsOpen W)
    (hf : ContDiffOn ℝ 2 f (H₀ ∩ O)) (hη : ContDiffOn ℝ 1 η W)
    (hWf : MapsTo f (H₀ ∩ O) W) (hrO : ∀ θ ∈ Icc 0 π, circleMap x₀ r θ ∈ O)
    (h0 : η (f (x₀ + r)) = 0) (hB : ∀ z ∈ H₀ ∩ O, ‖fderiv ℝ η (f z)‖ ≤ B) :
    |∫ θ in 0..π, η (f (circleMap x₀ r θ))
        (fun _ ↦ Df (circleMap x₀ r θ) (circleMap 0 r θ * I))| ≤
      (B * π) * ∫ θ in 0..π, ‖Df (circleMap x₀ r θ) (circleMap 0 r θ * I)‖ ^ 2 := by
  have him (θ : ℝ) : (circleMap x₀ r θ).im = x₀.im + r * Real.sin θ := by
    simp [circleMap, Complex.exp_mul_I, Complex.mul_im, ← Complex.ofReal_sin, add_comm]
  have hmem (θ : ℝ) (hθ : θ ∈ Icc 0 π) : circleMap x₀ r θ ∈ H₀ ∩ O := by
    refine ⟨?_, hrO θ hθ⟩
    change x₀.im ≤ (circleMap x₀ r θ).im
    rw [him]
    linarith [mul_nonneg hr.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
  let γ := f ∘ circleMap x₀ r
  let γ' (θ : ℝ) := Df (circleMap x₀ r θ) (circleMap 0 r θ * I)
  have hγ : ContinuousOn γ (Icc 0 π) :=
    hf.continuousOn.comp (continuous_circleMap x₀ r).continuousOn hmem
  have hγ' : ContinuousOn γ' (Icc 0 π) :=
    ((continuousOn_fderivWithin_halfPlane hO hf).comp
      (continuous_circleMap x₀ r).continuousOn hmem).clm_apply
        ((continuous_circleMap 0 r).mul continuous_const).continuousOn
  have hd (θ : ℝ) (hθ : θ ∈ Ioo 0 π) : HasDerivAt γ (γ' θ) θ := by
    have him' : x₀.im < (circleMap x₀ r θ).im := by
      rw [him, lt_add_iff_pos_right]
      exact mul_pos hr (Real.sin_pos_of_pos_of_lt_pi hθ.1 hθ.2)
    have hH := halfPlane_mem_nhds_of_im_lt him'
    have hdiff := hf.contDiffAt (inter_mem hH (hO.mem_nhds (hrO θ (Ioo_subset_Icc_self hθ))))
    simpa only [γ, γ', fderivWithin_of_mem_nhds hH] using
      (hdiff.differentiableAt two_ne_zero).hasFDerivAt.comp_hasDerivAt θ
        (hasDerivAt_circleMap x₀ r θ)
  simpa only [Real.norm_eq_abs, sub_zero, γ, γ', Function.comp_apply] using
    norm_integral_oneForm_le_of_zero_endpoint Real.pi_pos.le hW hη
      (hWf.comp hmem) hγ hγ' hd (by simpa [γ, circleMap] using h0)
      (fun θ hθ ↦ hB _ (hmem θ hθ))

/-- When the ambient one-form vanishes on the real diameter, the integral of its
pulled-back exterior derivative over the half-annulus is the difference of the
outer and inner relative actions. -/
theorem integral_upperHalfAnnulus_eq_sub_relativeAction {a b : ℝ} {g : ℂ → ℝ}
    (ha : 0 ≤ a) (hab : a ≤ b) (hO : IsOpen O) (hW : IsOpen W)
    (hf : ContDiffOn ℝ 2 f (H₀ ∩ O)) (hη : ContDiffOn ℝ 1 η W)
    (hWf : MapsTo f (H₀ ∩ O) W)
    (hA : {z : ℂ | x₀.im ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b} ⊆ O)
    (hg : ContinuousOn g (H₀ ∩ O))
    (hgd : ∀ z ∈ H₀ ∩ O, x₀.im < z.im →
      extDeriv η (f z) ![Df z 1, Df z I] = g z)
    (hL : ∀ z ∈ O, z.im = x₀.im → η (f z) = 0) :
    ∫ z in {z : ℂ | x₀.im ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b}, g z =
      (∫ θ in 0..π, η (f (circleMap x₀ b θ))
        (fun _ ↦ Df (circleMap x₀ b θ) (circleMap 0 b θ * I))) -
        ∫ θ in 0..π, η (f (circleMap x₀ a θ))
          (fun _ ↦ Df (circleMap x₀ a θ) (circleMap 0 a θ * I)) := by
  set S : Set ℂ := {z : ℂ | x₀.im ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b}
  let ηf (z : ℂ) := (η (f z)).compContinuousLinearMap (Df z)
  let ηfull (z : ℂ) := (η (f z)).compContinuousLinearMap (fderiv ℝ f z)
  have hsub : S ⊆ H₀ ∩ O := fun z hz ↦ ⟨hz.1, hA hz⟩
  have hCLM := ContinuousAlternatingMap.contDiff_compContinuousLinearMapCLM
    (𝕜 := ℝ) (E := ℂ) (F := V) (G := ℝ) (ι := Fin 1) 1 (by simp)
  have hform : ContinuousOn ηf S :=
    (hCLM.continuous.comp_continuousOn ((continuousOn_fderivWithin_halfPlane hO hf).mono
      hsub)).clm_apply ((hη.continuousOn.comp hf.continuousOn hWf).mono hsub)
  have hd (z : ℂ) (h₁ : x₀.im < z.im) (h₂ : a < ‖z - x₀‖) (h₃ : ‖z - x₀‖ < b) :
      DifferentiableAt ℝ ηf z ∧ extDeriv ηf z ![1, I] = g z := by
    have hz := hsub (show z ∈ S from ⟨h₁.le, h₂.le, h₃.le⟩)
    have hH := halfPlane_mem_nhds_of_im_lt h₁
    have hfz := hf.contDiffAt (inter_mem hH (hO.mem_nhds hz.2))
    have hηz := hη.contDiffAt (hW.mem_nhds (hWf hz))
    have heq : ηf =ᶠ[𝓝 z] ηfull := by
      filter_upwards [(isOpen_lt continuous_const continuous_im).mem_nhds h₁] with w hw
      simp [ηf, ηfull, fderivWithin_of_mem_nhds (halfPlane_mem_nhds_of_im_lt hw)]
    refine ⟨((hfz.differentialForm_pullback hηz).differentiableAt one_ne_zero).congr_of_eventuallyEq
      heq, ?_⟩
    have h := congrArg (fun A ↦ A ![1, I])
      (extDeriv_pullback (ω := η) (hηz.differentiableAt one_ne_zero) hfz (by norm_num))
    rw [heq.extDeriv_eq]
    refine h.trans ?_
    simp only [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    have hvec : (⇑(Df z) ∘ (![1, I] : Fin 2 → ℂ)) = ![Df z 1, Df z I] := by
      funext j
      fin_cases j <;> rfl
    rw [← fderivWithin_of_mem_nhds hH, hvec]
    exact hgd z hz h₁
  have hstokes := integral_upperHalfAnnulus_eq_of_extDeriv_eq x₀ ha hab hform (hg.mono hsub) hd
  have hdiam (ε : ℝ) (hε : |ε| = 1) :
      (∫ r in a..b, ηf (x₀ + ε * r) (fun _ ↦ 1)) = 0 := by
    rw [← intervalIntegral.integral_zero (a := a) (b := b) (μ := volume) (E := ℝ)]
    refine intervalIntegral.integral_congr fun r hr ↦ ?_
    rw [uIcc_of_le hab] at hr
    have him : (x₀ + ε * r).im = x₀.im := by simp
    have hrS : x₀ + ε * r ∈ S := by
      refine ⟨him.ge, ?_⟩
      simpa [hε, abs_of_nonneg (ha.trans hr.1)] using hr
    simp [ηf, hL _ (hA hrS) him]
  have hplus : (∫ r in a..b, ηf (x₀ + r) (fun _ ↦ 1)) = 0 := by simpa using hdiam 1 (by simp)
  have hminus : (∫ r in a..b, ηf (x₀ - r) (fun _ ↦ 1)) = 0 := by
    simpa [sub_eq_add_neg] using hdiam (-1) (by simp)
  rw [hplus, hminus, add_zero, add_zero] at hstokes
  simpa only [ηf, ContinuousAlternatingMap.compContinuousLinearMap_apply, Function.comp_def]
    using hstokes

/-- If an ambient primitive vanishes on the diameter, its exterior derivative pulls back
to a finite nonnegative density, and that density bounds the squared derivative, the
half-disc area satisfies a radial Euler inequality. -/
theorem exists_boundaryHalfDisc_areaEuler_of_relativePrimitive
    {R B D : ℝ} (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hW : IsOpen W) (hf : ContDiffOn ℝ 2 f (H₀ ∩ (ball x₀ R \ {x₀})))
    (hη : ContDiffOn ℝ 1 η W) (hWf : MapsTo f (H₀ ∩ (ball x₀ R \ {x₀})) W)
    {g : ℂ → ℝ} (hg : ContinuousOn g (H₀ ∩ (ball x₀ R \ {x₀})))
    (hgi : IntegrableOn g (H₀ ∩ ball x₀ R))
    (hpos : ∀ z ∈ H₀ ∩ (ball x₀ R \ {x₀}), 0 ≤ g z)
    (hgd : ∀ z ∈ H₀ ∩ (ball x₀ R \ {x₀}), x₀.im < z.im →
      extDeriv η (f z) ![Df z 1, Df z I] = g z)
    (hL : ∀ z ∈ ball x₀ R \ {x₀}, z.im = x₀.im → η (f z) = 0)
    (hηD : ∀ z ∈ H₀ ∩ (ball x₀ R \ {x₀}), ‖fderiv ℝ η (f z)‖ ≤ B)
    (hfD : ∀ z ∈ H₀ ∩ (ball x₀ R \ {x₀}), ‖Df z‖ ^ 2 ≤ D * g z) :
    ∃ α > 0, let E (r : ℝ) := ∫ z in H₀ ∩ ball x₀ r, g z
      ∀ r ∈ Ioo 0 R, α * E r ≤ r * deriv E r := by
  let O := ball x₀ R \ {x₀}
  have hO : IsOpen O := isOpen_ball.sdiff isClosed_singleton
  let E (r : ℝ) := ∫ z in H₀ ∩ ball x₀ r, g z
  let e (r : ℝ) := r * ∫ θ in 0..π, g (circleMap x₀ r θ)
  let A (r : ℝ) := ∫ θ in 0..π, η (f (circleMap x₀ r θ))
    (fun _ ↦ Df (circleMap x₀ r θ) (circleMap 0 r θ * I))
  let C := 1 + B * π * D
  have hC : 0 < C := by dsimp [C]; positivity
  have hH : MeasurableSet H₀ := (isClosed_le continuous_const continuous_im).measurableSet
  have hE (r : ℝ) (hr : r ∈ Ioo 0 R) : HasDerivAt E (e r) r :=
    by simpa only [E, e, smul_eq_mul] using hasDerivAt_upperHalfDiscIntegral hgi hg hr
  have hE0 (r : ℝ) (hr : r ∈ Ioo 0 R) : 0 ≤ E r := by
    apply setIntegral_nonneg_of_ae_restrict
    filter_upwards [ae_restrict_mem (hH.inter measurableSet_ball),
      ae_restrict_of_ae (volume.ae_ne x₀)] with z hz hne
    exact hpos z ⟨hz.1, ball_subset_ball hr.2.le hz.2, hne⟩
  have hS (a b : ℝ) (ha : 0 < a) (hb : b < R)
      (z : ℂ) (hz : a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b) : z ∈ O := by
    refine ⟨mem_ball_iff_norm.2 (hz.2.trans_lt hb), ?_⟩
    intro hz0
    have he : z = x₀ := hz0
    rw [he, sub_self, norm_zero] at hz
    exact ha.not_ge hz.1
  have hdist (r θ : ℝ) (hr : 0 ≤ r) : ‖circleMap x₀ r θ - x₀‖ = r := by
    exact norm_circleMap_sub_center x₀ hr θ
  have harc (r : ℝ) (hr : r ∈ Ioo 0 R) (θ : ℝ) (hθ : θ ∈ Icc 0 π) :
      circleMap x₀ r θ ∈ H₀ ∩ O := by
    refine ⟨?_, hS r r hr.1 hr.2 _ (by rw [hdist _ _ hr.1.le]; exact ⟨le_rfl, le_rfl⟩)⟩
    have him : (circleMap x₀ r θ).im = x₀.im + r * Real.sin θ := by
      simp [circleMap, Complex.exp_mul_I, Complex.mul_im, ← Complex.ofReal_sin, add_comm]
    change x₀.im ≤ (circleMap x₀ r θ).im
    rw [him]
    linarith [mul_nonneg hr.1.le (Real.sin_nonneg_of_nonneg_of_le_pi hθ.1 hθ.2)]
  have hflux (r : ℝ) (hr : r ∈ Ioo 0 R) : |A r| ≤ C * (r * e r) := by
    have hplus : x₀ + r ∈ O := by
      simpa [circleMap] using (harc r hr 0 ⟨le_rfl, Real.pi_pos.le⟩).2
    have hbound := abs_relativeAction_upperHalfCircle_le hr.1 hO hW hf hη hWf
      (fun θ hθ ↦ (harc r hr θ hθ).2) (hL _ hplus (by simp)) hηD
    refine hbound.trans ?_
    have hDc : ContinuousOn (fun θ ↦ Df (circleMap x₀ r θ) (circleMap 0 r θ * I))
        (Icc 0 π) :=
      ((continuousOn_fderivWithin_halfPlane hO hf).comp
        (continuous_circleMap x₀ r).continuousOn (harc r hr)).clm_apply
          ((continuous_circleMap 0 r).mul continuous_const).continuousOn
    have hgc := hg.comp (continuous_circleMap x₀ r).continuousOn (harc r hr)
    have hle : (∫ θ in 0..π, ‖Df (circleMap x₀ r θ) (circleMap 0 r θ * I)‖ ^ 2) ≤
        (r ^ 2 * D) * (∫ θ in 0..π, g (circleMap x₀ r θ)) := by
      rw [← intervalIntegral.integral_const_mul]
      refine intervalIntegral.integral_mono_on Real.pi_pos.le
        (hDc.norm.pow 2 |>.intervalIntegrable_of_Icc Real.pi_pos.le)
        ((hgc.const_mul _).intervalIntegrable_of_Icc Real.pi_pos.le) fun θ hθ ↦ ?_
      have hv : ‖circleMap 0 r θ * I‖ = r := by
        simp [norm_circleMap_zero, abs_of_nonneg hr.1.le]
      have hop := (Df (circleMap x₀ r θ)).le_opNorm (circleMap 0 r θ * I)
      rw [hv] at hop
      calc
        _ ≤ (‖Df (circleMap x₀ r θ)‖ * r) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) hop 2
        _ = r ^ 2 * ‖Df (circleMap x₀ r θ)‖ ^ 2 := by ring
        _ ≤ _ := by
          rw [mul_assoc]
          exact mul_le_mul_of_nonneg_left (hfD _ (harc r hr θ hθ)) (sq_nonneg _)
    have htotal : 0 ≤ ∫ θ in 0..π, g (circleMap x₀ r θ) :=
      intervalIntegral.integral_nonneg Real.pi_pos.le fun θ hθ ↦ hpos _ (harc r hr θ hθ)
    calc
      _ ≤ (B * π) * ((r ^ 2 * D) * (∫ θ in 0..π, g (circleMap x₀ r θ))) :=
        mul_le_mul_of_nonneg_left hle (by positivity)
      _ = (B * π * D) * (r * e r) := by dsimp [e]; ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (by dsimp [C]; linarith)
        (mul_nonneg hr.1.le (mul_nonneg hr.1.le htotal))
  have hdifference (a b : ℝ) (ha : a ∈ Ioo 0 R) (hb : b ∈ Ioo 0 R) (hab : a ≤ b) :
      E b - E a = A b - A a := by
    let S := {z : ℂ | x₀.im ≤ z.im ∧ a ≤ ‖z - x₀‖ ∧ ‖z - x₀‖ ≤ b}
    have hstokes : (∫ z in S, g z) = A b - A a :=
      integral_upperHalfAnnulus_eq_sub_relativeAction ha.1.le hab hO hW hf hη hWf
        (fun z hz ↦ hS a b ha.1 hb.2 z hz.2) hg hgd hL
    have houter : H₀ ∩ closedBall x₀ b =ᵐ[volume] H₀ ∩ ball x₀ b :=
      EventuallyEqSet.rfl.inter (volume.addHaar_closedBall_ae_eq_ball x₀ b)
    have hset : S = (H₀ ∩ closedBall x₀ b) \ (H₀ ∩ ball x₀ a) := by
      ext z
      simp only [S, mem_ofPred_eq, Set.mem_sdiff, mem_inter_iff, mem_closedBall, mem_ball,
        dist_eq_norm, not_and, not_lt]
      tauto
    rw [hset, setIntegral_congr_set (ae_eq_set_sdiff houter EventuallyEqSet.rfl),
      setIntegral_sdiff (hH.inter measurableSet_ball)
        (hgi.mono_set (inter_subset_inter_right _ (ball_subset_ball hb.2.le)))
        (inter_subset_inter_right _ (ball_subset_ball hab))] at hstokes
    exact hstokes
  have hlim : Tendsto (fun s ↦ ∫ z in ball x₀ s, g z ∂(volume.restrict (H₀ ∩ ball x₀ R)))
      (𝓝 0) (𝓝 0) := hgi.tendsto_setIntegral_ball_nhds_zero x₀
  refine ⟨C⁻¹, inv_pos.mpr hC, fun r hr ↦ ?_⟩
  rw [← div_eq_inv_mul, div_le_iff₀ hC, mul_comm (r * deriv E r), (hE r hr).deriv]
  refine le_of_forall_pos_le_add fun ε hε ↦ ?_
  change E r ≤ C * (r * e r) + ε
  have hsmall_pos : 0 < ε / (1 + C) := div_pos hε (by positivity)
  obtain ⟨s, hs, hsmall⟩ := Metric.tendsto_nhds_nhds.1 hlim (ε / (1 + C)) (by positivity)
  obtain ⟨a, ha, ha'⟩ := exists_mem_Ioo_mul_lt_of_hasDerivAt
    (f := E) (f' := e) (lt_min hs hr.1) hsmall_pos
    (fun t ht ↦ hE t ⟨ht.1, (ht.2.trans_le (min_le_right _ _)).trans hr.2⟩)
    (fun t ht ↦ hE0 t ⟨ht.1, (ht.2.trans_le (min_le_right _ _)).trans hr.2⟩)
  have har := ha.2.trans_le (min_le_right _ _)
  have haR : a ∈ Ioo 0 R := ⟨ha.1, har.trans hr.2⟩
  have hEa : E a < ε / (1 + C) := by
    have hd : dist a 0 < s := by
      simpa only [Real.dist_eq, sub_zero, abs_of_pos ha.1] using
        ha.2.trans_le (min_le_left _ _)
    have h := hsmall hd
    rw [Real.dist_eq, sub_zero, Measure.restrict_restrict measurableSet_ball,
      inter_left_comm, inter_eq_left.2 (ball_subset_ball haR.2.le)] at h
    exact (le_abs_self _).trans_lt h
  have heqa := hdifference a r haR hr har.le
  have hAr := (le_abs_self _).trans (hflux r hr)
  have hAa := (neg_le_abs _).trans (hflux a haR)
  have ha'' := mul_le_mul_of_nonneg_left ha'.le hC.le
  have hcancel : (1 + C) * (ε / (1 + C)) = ε :=
    mul_div_cancel₀ _ (by positivity)
  nlinarith only [heqa, hAr, hAa, ha'', hEa, hcancel]

end JainFirst
