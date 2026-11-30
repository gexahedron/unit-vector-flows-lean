module

public import JainFirst.Analysis.SpatialChartMixedDifferential
import all JainFirst.Analysis.SpatialChartMixedDifferential
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# The fibre derivative of the geometric spatial residual

At a zero of the actual chart residual, differentiating the inverse fibre
frame contributes zero. The mixed derivatives give exactly the first jets
of the transition frame that occur in the completed product rule.
-/

public noncomputable section

open Function
open scoped ContDiff

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {Z V W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The chart residual with the fibre variable held fixed in both base derivatives. -/
@[expose] def spatialChartCRResidual (Φ : Z × V → W) (A : W → W →L[ℝ] W)
    (ds dt : Z) (z : Z) (x : V) : W :=
  chartBaseFDeriv Φ z x ds + A (Φ (z, x)) (chartBaseFDeriv Φ z x dt)

/-- Differentiating the actual pulled-back geometric residual at a zero
produces the zeroth-order chart term and both product-rule terms of the
coordinate frame. -/
theorem fderiv_spatialChartCRResidual_in_frame {Φ : Z × V → W}
    {A : W → W →L[ℝ] W} {H : Z × V → W →L[ℝ] V} {z : Z} {x : V}
    (hΦ : ContDiffAt ℝ 2 Φ (z, x)) (hA : DifferentiableAt ℝ A (Φ (z, x)))
    (hH : DifferentiableAt ℝ (fun q ↦ H (z, q)) x)
    (ds dt : Z) (hzero : spatialChartCRResidual Φ A ds dt z x = 0) (v : V) :
    fderiv ℝ (fun y ↦ H (z, y) (spatialChartCRResidual Φ A ds dt z y)) x v =
      H (z, x) (fderiv ℝ A (Φ (z, x)) (chartFibreFDeriv Φ z x v)
        (chartBaseFDeriv Φ z x dt) +
        fderiv ℝ (fun w ↦ chartFibreFDeriv Φ w x) z ds v +
        A (Φ (z, x)) (fderiv ℝ (fun w ↦ chartFibreFDeriv Φ w x) z dt v)) := by
  let Φx := fun q : V ↦ Φ (z, q)
  let D := fun q : V ↦ chartBaseFDeriv Φ z q
  let D' := fderiv ℝ D x
  let J := A ∘ Φx
  let J' := (fderiv ℝ A (Φ (z, x))).comp (chartFibreFDeriv Φ z x)
  have hΦd : DifferentiableAt ℝ Φ (z, x) := hΦ.differentiableAt (by simp)
  have hΦx : HasFDerivAt Φx (chartFibreFDeriv Φ z x) x :=
    (hΦd.comp x (hasFDerivAt_insertFibre z x).differentiableAt).hasFDerivAt
  have hJ : HasFDerivAt J J' x := hA.hasFDerivAt.comp x hΦx
  have hD : HasFDerivAt D D' x :=
    (hasFDerivAt_chartBaseFDeriv_fibre hΦ).differentiableAt.hasFDerivAt
  have hdir (a : Z) : HasFDerivAt (fun q ↦ D q a) (D'.flip a) x := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      hD.clm_apply (hasFDerivAt_const a x)
  have hR : HasFDerivAt (fun q ↦ spatialChartCRResidual Φ A ds dt z q)
      (D'.flip ds + (J x).comp (D'.flip dt) + J'.flip (D x dt)) x := by
    have h := (hdir ds).add (hJ.clm_apply (hdir dt))
    have he : ((fun q ↦ D q ds) + fun q ↦ J q (D q dt)) =
        fun q ↦ spatialChartCRResidual Φ A ds dt z q := by
      funext q
      rfl
    rw [← he]
    simpa only [add_assoc] using h
  have h := (hH.hasFDerivAt.clm_apply hR).fderiv
  rw [h]
  simp only [add_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    hzero, map_zero, add_zero, J, Φx, J', D, D', Function.comp_apply]
  rw [← chart_mixed_fderiv_eq hΦ ds v, ← chart_mixed_fderiv_eq hΦ dt v]
  congr 1
  abel

/-- The actual inverse of the fibre Jacobian is a differentiable transition
at any invertible fibre, so its contribution has the exact zero-residual rule. -/
theorem fderiv_spatialChartCRResidual_in_inverseFrame [CompleteSpace V]
    {Φ : Z × V → W} {A : W → W →L[ℝ] W} {z : Z} {x : V}
    (hΦ : ContDiffAt ℝ 2 Φ (z, x)) (hA : DifferentiableAt ℝ A (Φ (z, x)))
    (hInv : (chartFibreFDeriv Φ z x).IsInvertible)
    (ds dt : Z) (hzero : spatialChartCRResidual Φ A ds dt z x = 0) (v : V) :
    fderiv ℝ (fun y ↦ (chartFibreFDeriv Φ z y).inverse
      (spatialChartCRResidual Φ A ds dt z y)) x v =
      (chartFibreFDeriv Φ z x).inverse (fderiv ℝ A (Φ (z, x)) (chartFibreFDeriv Φ z x v)
        (chartBaseFDeriv Φ z x dt) +
        fderiv ℝ (fun w ↦ chartFibreFDeriv Φ w x) z ds v +
        A (Φ (z, x)) (fderiv ℝ (fun w ↦ chartFibreFDeriv Φ w x) z dt v)) := by
  have hf : ContDiffAt ℝ 2 (fun q : V ↦ Φ (z, q)) x :=
    hΦ.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hd : DifferentiableAt ℝ (fun q ↦ chartFibreFDeriv Φ z q) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact fderiv_spatialChartCRResidual_in_frame
    (H := fun q ↦ (chartFibreFDeriv Φ q.1 q.2).inverse) hΦ hA
    (hd.clm_inverse_of_completeSpace hInv) ds dt hzero v

end JainFirst.Analysis
