module

public import JainFirst.Analysis.SpatialChartHamiltonianDifferential

/-!
# The fibre derivative of a spatial Hamiltonian residual

At an actual solution, the derivative of the output frame contributes
zero. The remaining derivative keeps the Hamiltonian vector field and
both mixed derivatives of the same chart.
-/

public noncomputable section

open Function
open scoped ContDiff

namespace JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {Z V W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- The physical Hamiltonian residual with the spatial fibre held fixed. -/
@[expose] def spatialChartHamiltonianResidual (Φ : Z × V → W)
    (J : W → W →L[ℝ] W) (X : W → W) (ds dt : Z) (z : Z) (x : V) : W :=
  chartBaseFDeriv Φ z x ds +
    J (Φ (z, x)) (chartBaseFDeriv Φ z x dt - X (Φ (z, x)))

/-- Differentiate the actual Hamiltonian residual at a solution, in an
arbitrary differentiable output frame. All derivatives use the original
chart and the original Hamiltonian vector field. -/
theorem fderiv_spatialChartHamiltonianResidual_in_frame {Φ : Z × V → W}
    {J : W → W →L[ℝ] W} {X : W → W} {R : Z × V → W →L[ℝ] V} {z : Z} {x : V}
    (hΦ : ContDiffAt ℝ 2 Φ (z, x)) (hJ : DifferentiableAt ℝ J (Φ (z, x)))
    (hX : DifferentiableAt ℝ X (Φ (z, x)))
    (hR : DifferentiableAt ℝ (fun q ↦ R (z, q)) x)
    (ds dt : Z) (hzero : spatialChartHamiltonianResidual Φ J X ds dt z x = 0)
    (v : V) :
    fderiv ℝ (fun y ↦ R (z, y) (spatialChartHamiltonianResidual Φ J X ds dt z y)) x v =
      R (z, x) (fderiv ℝ (fun w ↦ chartFibreFDeriv Φ w x) z ds v +
        J (Φ (z, x)) (fderiv ℝ (fun w ↦ chartFibreFDeriv Φ w x) z dt v -
          fderiv ℝ X (Φ (z, x)) (chartFibreFDeriv Φ z x v)) +
        fderiv ℝ J (Φ (z, x)) (chartFibreFDeriv Φ z x v)
          (chartBaseFDeriv Φ z x dt - X (Φ (z, x)))) := by
  have h := fderiv_spatialChartPerturbedCRResidual_in_frame
    (A := fun _ ↦ J) (X := fun _ ↦ X) (H := R) hΦ hJ hX hR ds dt hzero v
  calc
    _ = R (z, x) (fderiv ℝ J (Φ (z, x)) (chartFibreFDeriv Φ z x v)
        (chartBaseFDeriv Φ z x dt - X (Φ (z, x))) -
        J (Φ (z, x)) (fderiv ℝ X (Φ (z, x)) (chartFibreFDeriv Φ z x v)) +
        fderiv ℝ (fun w ↦ chartFibreFDeriv Φ w x) z ds v +
        J (Φ (z, x)) (fderiv ℝ (fun w ↦ chartFibreFDeriv Φ w x) z dt v)) := h
    _ = _ := by
      congr 1
      simp only [map_sub]
      abel

end JainFirst.Analysis
