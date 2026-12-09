module

public import JainFirst.Analysis.SpatialChartCRDifferential
import all JainFirst.Analysis.SpatialChartCRDifferential

/-! At a preglued map the inverse-frame derivative multiplies a
generally nonzero centre residual and is retained in the first jet. -/

public noncomputable section

open Function
open scoped ContDiff

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {Z V W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The exact displaced first jet, including the differentiated inverse frame
at a nonzero geometric residual. -/
theorem fderiv_spatialChartCRResidual_in_frame_at_preglue {Φ : Z × V → W}
    {A : W → W →L[ℝ] W} {H : Z × V → W →L[ℝ] V} {z : Z} {x : V}
    (hΦ : ContDiffAt ℝ 2 Φ (z, x)) (hA : DifferentiableAt ℝ A (Φ (z, x)))
    (hH : DifferentiableAt ℝ (fun q ↦ H (z, q)) x)
    (ds dt : Z) (v : V) :
    fderiv ℝ (fun y ↦ H (z, y) (spatialChartCRResidual Φ A ds dt z y)) x v =
      H (z, x) (fderiv ℝ A (Φ (z, x)) (chartFibreFDeriv Φ z x v)
        (chartBaseFDeriv Φ z x dt) +
        fderiv ℝ (fun w ↦ chartFibreFDeriv Φ w x) z ds v +
        A (Φ (z, x)) (fderiv ℝ (fun w ↦ chartFibreFDeriv Φ w x) z dt v)) +
      fderiv ℝ (fun q ↦ H (z,q)) x v (spatialChartCRResidual Φ A ds dt z x) := by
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
    J, Φx, J', D, D', Function.comp_apply]
  rw [← chart_mixed_fderiv_eq hΦ ds v, ← chart_mixed_fderiv_eq hΦ dt v]
  congr 1
  abel

end JainFirst.Analysis
