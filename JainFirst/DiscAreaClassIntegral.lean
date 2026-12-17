module

public import JainFirst.DiscAreaClassSource
public import JainFirst.StableExtraction2Area
import all JainFirst.DiscAreaClassSource
import all JainFirst.StripRelativeClassSmooth
import TauCeti.Geometry.Manifold.DifferentialForm.Pullback.Smooth
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic

/-!
# Integration over a collared polar square

For a disc smooth up to its boundary, the integral over its collared polar square equals the
integral of its symplectic area density over the closed disc. This is a change of variables
statement and does not require a holomorphic equation or a boundary condition on the target.
-/

public noncomputable section

open CategoryTheory Complex Filter Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff Manifold Topology

namespace JainFirst.DiscAreaComparison

set_option backward.isDefEq.respectTransparency false

local notation "P" => 𝓘(ℝ, ℝ × ℝ)
local notation "χ" => Real.smoothTransition
local notation "T" => Icc (0 : ℝ) 1

private def polarDerivative (z : ℝ × ℝ) : (ℝ × ℝ) →L[ℝ] ℂ :=
  (Complex.equivRealProdCLM.symm.toContinuousLinearMap.comp
    (fderivPolarCoordSymm (χ z.1, 2 * Real.pi * z.2))).comp
      (((deriv χ z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
        ((2 * Real.pi) • ContinuousLinearMap.snd ℝ ℝ ℝ))

private theorem hasFDerivAt_polarParam (z : ℝ × ℝ) :
    HasFDerivAt polarParam (polarDerivative z) z := by
  have hχ : HasFDerivAt (fun w : ℝ × ℝ ↦ χ w.1)
      ((deriv χ z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (hasDerivAt_smoothTransition z.1).comp_hasFDerivAt z hasFDerivAt_fst
  have hθ : HasFDerivAt (fun w : ℝ × ℝ ↦ (2 * Real.pi) * w.2)
      ((2 * Real.pi) • ContinuousLinearMap.snd ℝ ℝ ℝ) z :=
    hasFDerivAt_snd.const_smul (2 * Real.pi)
  have h := (hasFDerivAt_add_polarCoord_symm (χ z.1, 2 * Real.pi * z.2) 0).comp z
    (hχ.prodMk hθ)
  convert h using 1
  · funext w
    exact (add_polarCoord_symm_eq_circleMap 0 (χ w.1, 2 * Real.pi * w.2)).symm
  · rfl

private theorem polarDerivative_fst (z : ℝ × ℝ) :
    polarDerivative z (1, 0) =
      deriv χ z.1 • Complex.exp ((2 * Real.pi * z.2 : ℝ) * Complex.I) := by
  have h : (((deriv χ z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((2 * Real.pi) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (1, 0) =
      deriv χ z.1 • ((1, 0) : ℝ × ℝ) := by simp
  rw [polarDerivative, ContinuousLinearMap.comp_apply, h, map_smul]
  change deriv χ z.1 • (Complex.equivRealProdCLM.symm
    (fderivPolarCoordSymm _ (1, 0))) = _
  exact congrArg (deriv χ z.1 • ·)
    (equivRealProd_symm_fderivPolarCoordSymm_apply_one_zero _)

private theorem polarDerivative_snd (z : ℝ × ℝ) :
    polarDerivative z (0, 1) = (2 * Real.pi) • (polarParam z * Complex.I) := by
  have h : (((deriv χ z.1) • ContinuousLinearMap.fst ℝ ℝ ℝ).prod
      ((2 * Real.pi) • ContinuousLinearMap.snd ℝ ℝ ℝ)) (0, 1) =
      (2 * Real.pi) • ((0, 1) : ℝ × ℝ) := by simp
  rw [polarDerivative, ContinuousLinearMap.comp_apply, h, map_smul]
  change (2 * Real.pi) • (Complex.equivRealProdCLM.symm
    (fderivPolarCoordSymm _ (0, 1))) = _
  exact congrArg ((2 * Real.pi) • ·)
    (equivRealProd_symm_fderivPolarCoordSymm_apply_zero_one _)

private theorem alternating_polar (ψ : ℂ [⋀^Fin 2]→L[ℝ] ℝ) (r θ : ℝ) :
    ψ ![Complex.exp ((θ : ℂ) * Complex.I), circleMap 0 r θ * Complex.I] =
      r * ψ ![1, Complex.I] := by
  let B := ψ.toMultilinearMap.toBilinMap
  have hb (v w : ℂ) : B v w = ψ ![v, w] := MultilinearMap.toBilinMap_apply _ _ _
  have h₂ (v w : ℂ) : B v w - B w v = (2 : ℝ) • B v w := by
    rw [← ψ.toAlternatingMap.isAlt_toBilinMap.neg v w, sub_neg_eq_add, two_smul]
  have h := B.apply_exp_circleMap_sub_swap (LinearMap.id : ℂ →ₗ[ℝ] ℂ) r θ
  rw [h₂, h₂, smul_comm] at h
  exact (hb _ _).symm.trans
    ((smul_right_injective ℝ (two_ne_zero' ℝ) h).trans (by rw [hb]; rfl))

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {L : Set M}

omit [IsManifold I ∞ M] in
/-- Composing a smooth disc with the collared polar parameter is globally smooth. -/
theorem contMDiff_disc_polar (u : Floer.Disc I L) :
    ContMDiff P I ∞ (u ∘ polarParam) :=
  u.smooth.comp_contMDiff contDiff_polarParam.contMDiff polarParam_mem

/-- The Jacobian of the collared polar parameter in the complex orientation. -/
theorem planeAreaDensity_disc_polar (form : SmoothTwoForm I M) (u : Floer.Disc I L)
    (z : ℝ × ℝ) :
    planeAreaDensity form.val (u ∘ polarParam) z =
      deriv χ z.1 * (2 * Real.pi) * χ z.1 *
        boundaryAreaDensity form u Floer.closedDisc (polarParam z) := by
  let D := mfderivWithin 𝓘(ℝ, ℂ) I u Floer.closedDisc (polarParam z)
  have hd := (u.smooth.mdifferentiableOn (by simp) _ (polarParam_mem z)).hasMFDerivWithinAt
  have hc := hd.comp z
    (hasMFDerivAt_iff_hasFDerivAt.mpr (hasFDerivAt_polarParam z)).hasMFDerivWithinAt
    (s := univ) (fun w _ ↦ polarParam_mem w)
  have hder := (hasMFDerivWithinAt_univ.mp hc).mfderiv
  rw [planeAreaDensity, hder]
  change form.val (u (polarParam z))
    ![D (polarDerivative z (1, 0)), D (polarDerivative z (0, 1))] = _
  rw [polarDerivative_fst, polarDerivative_snd, map_smul, map_smul]
  let ψ : ℂ [⋀^Fin 2]→L[ℝ] ℝ :=
    (form.val (u (polarParam z))).compContinuousLinearMap D
  have hψ (v w : ℂ) : ψ ![v, w] = form.val (u (polarParam z)) ![D v, D w] := by
    rw [ContinuousAlternatingMap.compContinuousLinearMap_apply]
    congr 1
    funext i
    fin_cases i <;> rfl
  have hscale := (form.val (u (polarParam z))).map_smul_univ
    ![deriv χ z.1, 2 * Real.pi]
    ![D (Complex.exp ((2 * Real.pi * z.2 : ℝ) * Complex.I)), D (polarParam z * Complex.I)]
  have hv : (fun i ↦ ![deriv χ z.1, 2 * Real.pi] i •
      ![D (Complex.exp ((2 * Real.pi * z.2 : ℝ) * Complex.I)),
        D (polarParam z * Complex.I)] i) =
      ![deriv χ z.1 • D (Complex.exp ((2 * Real.pi * z.2 : ℝ) * Complex.I)),
        (2 * Real.pi) • D (polarParam z * Complex.I)] := by
    funext i
    fin_cases i <;> rfl
  rw [hv, Fin.prod_univ_two, smul_eq_mul] at hscale
  rw [hscale]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at *
  rw [← hψ]
  rw [polarParam]
  rw [alternating_polar]
  rw [hψ]
  rw [boundaryAreaDensity, SmoothBundleForm.eval₂_apply]
  change deriv χ z.1 * (2 * Real.pi) *
    (χ z.1 * form.val (u (polarParam z)) ![D (1 : ℂ), D Complex.I]) =
      deriv χ z.1 * (2 * Real.pi) * χ z.1 *
        form.val (u (polarParam z)) ![D (1 : ℂ), D Complex.I]
  ring

private theorem integral_polar_square (f : ℂ → ℝ)
    (hf : ContinuousOn f Floer.closedDisc) :
    (∫ z in unitSquare, (2 * Real.pi) * z.1 * f (circleMap 0 z.1 (2 * Real.pi * z.2))) =
      ∫ z in Floer.closedDisc, f z := by
  have hm {r θ : ℝ} (hr : r ∈ T) : circleMap 0 r θ ∈ Floer.closedDisc := by
    rw [mem_closedBall_zero_iff, norm_circleMap_zero, abs_of_nonneg hr.1]
    exact hr.2
  have hcont : ContinuousOn (fun z : ℝ × ℝ ↦
      (2 * Real.pi) * z.1 * f (circleMap 0 z.1 (2 * Real.pi * z.2))) unitSquare := by
    refine (continuousOn_const.mul continuous_fst.continuousOn).mul (hf.comp ?_ ?_)
    · unfold circleMap
      fun_prop
    · intro z hz
      exact hm hz.1
  have hangle (r : ℝ) : (∫ t in T, (2 * Real.pi) * r *
      f (circleMap 0 r (2 * Real.pi * t))) =
      r * ∫ θ in -Real.pi..Real.pi, f (circleMap 0 r θ) := by
    rw [integral_const_mul, mul_comm (2 * Real.pi) r, mul_assoc]
    congr 1
    rw [integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
    change (2 * Real.pi) • (∫ t in (0 : ℝ)..1, f (circleMap 0 r (2 * Real.pi * t))) = _
    rw [intervalIntegral.smul_integral_comp_mul_left
      (fun θ ↦ f (circleMap 0 r θ)), mul_zero, mul_one]
    have hp : Function.Periodic (fun θ ↦ f (circleMap 0 r θ)) (2 * Real.pi) :=
      fun θ ↦ congrArg f (periodic_circleMap 0 r θ)
    have h := hp.intervalIntegral_add_eq 0 (-Real.pi)
    rw [zero_add, show -Real.pi + 2 * Real.pi = Real.pi by ring] at h
    rw [h]
  rw [unitSquare, Measure.volume_eq_prod,
    setIntegral_prod _ (hcont.integrableOn_compact (isCompact_Icc.prod isCompact_Icc))]
  simp_rw [hangle]
  rw [integral_Icc_eq_integral_Ioc,
    ← intervalIntegral.integral_of_le (by norm_num : (0 : ℝ) ≤ 1)]
  have hS : {z : ℂ | 0 ≤ ‖z - 0‖ ∧ ‖z - 0‖ ≤ 1} = Floer.closedDisc := by
    ext z
    simp [Floer.closedDisc]
  have h := integral_annulus_eq_integral_circleMap (a := 0) (b := 1) (z₀ := 0)
    le_rfl zero_le_one (f := f) (by rwa [hS])
  rw [hS] at h
  exact h.symm

/-- The collared polar square has exactly the symplectic area of the original smooth disc. -/
theorem integral_planeAreaDensity_disc_polar (form : SmoothTwoForm I M) (u : Floer.Disc I L) :
    (∫ z in unitSquare, planeAreaDensity form.val (u ∘ polarParam) z) = u.area form := by
  let f := boundaryAreaDensity form u Floer.closedDisc
  have hD : UniqueDiffOn ℝ Floer.closedDisc :=
    uniqueDiffOn_convex (convex_closedBall _ _) (by
      rw [interior_closedBall (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0)]
      exact nonempty_ball.mpr zero_lt_one)
  have hf : ContinuousOn f Floer.closedDisc :=
    StableExtraction.continuousOn_boundaryAreaDensity form hD (u.smooth.of_le (by simp))
  let G : ℝ × ℝ → ℝ := fun z ↦
    (2 * Real.pi) * z.1 * f (circleMap 0 z.1 (2 * Real.pi * z.2))
  have hχ : χ '' T = T := by
    rw [image_Icc_of_monotoneOn zero_le_one Real.smoothTransition.continuous.continuousOn
      (Real.smoothTransition.monotone.monotoneOn _)]
    simp [Real.smoothTransition.zero_of_nonpos le_rfl,
      Real.smoothTransition.one_of_one_le le_rfl]
  have hchange := setIntegral_image_prod (A := T) (B := T) measurableSet_Icc measurableSet_Icc
    (fun x _ ↦ (hasDerivAt_smoothTransition x).hasDerivWithinAt)
    (fun x _ ↦ (hasDerivAt_id x).hasDerivWithinAt)
    smoothTransition_strictMonoOn.injOn (fun _ _ _ _ h ↦ h) G
  rw [hχ, image_id] at hchange
  calc
    (∫ z in unitSquare, planeAreaDensity form.val (u ∘ polarParam) z) =
        ∫ z in unitSquare, |deriv χ z.1 * 1| * G (χ z.1, id z.2) := by
      apply setIntegral_congr_fun (measurableSet_Icc.prod measurableSet_Icc)
      intro z _
      rw [planeAreaDensity_disc_polar]
      dsimp only [G, f, id]
      rw [mul_one, abs_of_nonneg (deriv_smoothTransition_nonneg _)]
      rw [polarParam]
      ring
    _ = ∫ z in unitSquare, G z := hchange.symm
    _ = u.area form := integral_polar_square f hf

end JainFirst.DiscAreaComparison
