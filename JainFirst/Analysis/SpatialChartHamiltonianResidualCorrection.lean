module

public import JainFirst.Analysis.SpatialChartHamiltonianDifferential
import all JainFirst.Analysis.SpatialChartMixedDifferential

/-!
# The nonzero-residual term in a framed fibre derivative

UNCOMPILED SOURCE CANDIDATE. Outside production and contribution manifests.

This is the full product rule underlying the existing at-zero theorem.
It retains the derivative of the output reader applied to the physical
chart residual. No smallness, zero equation, or frame-comparison estimate
is assumed or concluded.
-/

@[expose] public noncomputable section

open Function
open scoped ContDiff

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

variable {Z V W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The actual framed fibre derivative away from a zero. The final term
is the output-reader derivative multiplied by the unchanged residual. -/
theorem fderiv_spatialChartPerturbedCRResidual_in_frame_with_residual {Φ : Z × V → W}
    {A : Z → W → W →L[ℝ] W} {X : Z → W → W} {H : Z × V → W →L[ℝ] V} {z : Z} {x : V}
    (hΦ : ContDiffAt ℝ 2 Φ (z, x)) (hA : DifferentiableAt ℝ (A z) (Φ (z, x)))
    (hX : DifferentiableAt ℝ (X z) (Φ (z, x)))
    (hH : DifferentiableAt ℝ (fun q ↦ H (z, q)) x)
    (ds dt : Z) (v : V) :
    fderiv ℝ (fun y ↦ H (z, y) (spatialChartPerturbedCRResidual Φ A X ds dt z y)) x v =
      H (z, x) (fderiv ℝ (A z) (Φ (z, x)) (chartFibreFDeriv Φ z x v)
        (chartBaseFDeriv Φ z x dt - X z (Φ (z, x))) -
        A z (Φ (z, x)) (fderiv ℝ (X z) (Φ (z, x)) (chartFibreFDeriv Φ z x v)) +
        fderiv ℝ (fun w ↦ chartFibreFDeriv Φ w x) z ds v +
        A z (Φ (z, x)) (fderiv ℝ (fun w ↦ chartFibreFDeriv Φ w x) z dt v)) +
      fderiv ℝ (fun q ↦ H (z, q)) x v (spatialChartPerturbedCRResidual Φ A X ds dt z x) := by
  let Φx := fun q : V ↦ Φ (z, q)
  let D := fun q : V ↦ chartBaseFDeriv Φ z q
  let D' := fderiv ℝ D x
  let J := A z ∘ Φx
  let J' := (fderiv ℝ (A z) (Φ (z, x))).comp (chartFibreFDeriv Φ z x)
  let X' := (fderiv ℝ (X z) (Φ (z, x))).comp (chartFibreFDeriv Φ z x)
  let Y := fun q : V ↦ D q dt - X z (Φx q)
  have hΦd : DifferentiableAt ℝ Φ (z, x) := hΦ.differentiableAt (by simp)
  have hΦx : HasFDerivAt Φx (chartFibreFDeriv Φ z x) x :=
    (hΦd.comp x (hasFDerivAt_insertFibre z x).differentiableAt).hasFDerivAt
  have hJ : HasFDerivAt J J' x := hA.hasFDerivAt.comp x hΦx
  have hD : HasFDerivAt D D' x :=
    (hasFDerivAt_chartBaseFDeriv_fibre hΦ).differentiableAt.hasFDerivAt
  have hdir (a : Z) : HasFDerivAt (fun q ↦ D q a) (D'.flip a) x := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      hD.clm_apply (hasFDerivAt_const a x)
  have hY : HasFDerivAt Y (D'.flip dt - X') x := by
    have he : ((fun q ↦ D q dt) - X z ∘ Φx) = Y := by funext q; rfl
    rw [← he]
    exact (hdir dt).sub (hX.hasFDerivAt.comp x hΦx)
  have hR : HasFDerivAt (fun q ↦ spatialChartPerturbedCRResidual Φ A X ds dt z q)
      (D'.flip ds + (J x).comp (D'.flip dt - X') + J'.flip (Y x)) x := by
    have he : ((fun q ↦ D q ds) + fun q ↦ J q (Y q)) =
        fun q ↦ spatialChartPerturbedCRResidual Φ A X ds dt z q := by funext q; rfl
    rw [← he, add_assoc]
    exact (hdir ds).add (hJ.clm_apply hY)
  rw [(hH.hasFDerivAt.clm_apply hR).fderiv]
  simp only [add_apply, sub_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply,
    map_sub, J, Φx, J', X', Y, D, D', Function.comp_apply]
  rw [← chart_mixed_fderiv_eq hΦ ds v, ← chart_mixed_fderiv_eq hΦ dt v]
  congr 1
  congr 1
  abel

end JainFirst.Analysis
