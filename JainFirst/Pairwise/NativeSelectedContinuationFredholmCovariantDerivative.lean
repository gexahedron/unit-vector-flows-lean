module

public import JainFirst.Analysis.SpatialChartCRDifferential
import all JainFirst.Analysis.SpatialChartMixedDifferential

/-! Exact framed zeroth coefficient of the length-dependent continuation
residual, including the derivative of the original Hamiltonian vector field.
The source is held fixed only in the fibre differentiation; no source
derivative of the state or tube frame is dropped. -/

@[expose] public noncomputable section

open Function
open scoped ContDiff

namespace JainFirst.Pairwise.NativeSelectedContinuationFredholm

open JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000

variable {Z V W : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup W] [NormedSpace ℝ W]

/-- At each source point the coefficients J and X keep that point as well
as the original displaced target, including the two Hamiltonian times. -/
def spatialContinuationResidual (Φ : Z × V → W)
    (J : Z × W → W →L[ℝ] W) (X : Z × W → W)
    (ds dt : Z) (z : Z) (x : V) : W :=
  chartBaseFDeriv Φ z x ds +
    J (z, Φ (z, x)) (chartBaseFDeriv Φ z x dt - X (z, Φ (z, x)))

/-- The state derivative in an actual fibre frame at its zero. Besides the
two ordinary frame derivatives, it includes the complete term
`dJ · (u_t - X) - J dX`. Thus a physical Hamiltonian end cannot be
treated as a zero-order-decaying end before its genuine covariant gauge. -/
theorem fderiv_spatialContinuationResidual_in_frame
    {Φ : Z × V → W} {J : Z × W → W →L[ℝ] W} {X : Z × W → W}
    {H : Z × V → W →L[ℝ] V} {z : Z} {x : V}
    (hΦ : ContDiffAt ℝ 2 Φ (z, x))
    (hJ : DifferentiableAt ℝ (fun y ↦ J (z, y)) (Φ (z, x)))
    (hX : DifferentiableAt ℝ (fun y ↦ X (z, y)) (Φ (z, x)))
    (hH : DifferentiableAt ℝ (fun q ↦ H (z, q)) x) (ds dt : Z)
    (hzero : spatialContinuationResidual Φ J X ds dt z x = 0) (v : V) :
    fderiv ℝ (fun y ↦ H (z, y) (spatialContinuationResidual Φ J X ds dt z y)) x v =
      let c := chartFibreFDeriv Φ z x v
      H (z, x) (fderiv ℝ (fun y ↦ J (z, y)) (Φ (z, x)) c
        (chartBaseFDeriv Φ z x dt - X (z, Φ (z, x))) +
        fderiv ℝ (fun w ↦ chartFibreFDeriv Φ w x) z ds v +
        J (z, Φ (z, x)) (fderiv ℝ (fun w ↦ chartFibreFDeriv Φ w x) z dt v -
          fderiv ℝ (fun y ↦ X (z, y)) (Φ (z, x)) c)) := by
  let c := chartFibreFDeriv Φ z x
  let Φx (q : V) := Φ (z, q)
  let D (q : V) := chartBaseFDeriv Φ z q
  let D' := fderiv ℝ D x
  let Jx (q : V) := J (z, Φx q)
  let J' := (fderiv ℝ (fun y ↦ J (z, y)) (Φ (z, x))).comp c
  let Xx (q : V) := X (z, Φx q)
  let X' := (fderiv ℝ (fun y ↦ X (z, y)) (Φ (z, x))).comp c
  have hΦd := hΦ.differentiableAt (by simp)
  have hΦx : HasFDerivAt Φx c x :=
    (hΦd.comp x (hasFDerivAt_insertFibre z x).differentiableAt).hasFDerivAt
  have hJx : HasFDerivAt Jx J' x := by
    change HasFDerivAt ((fun y ↦ J (z,y)) ∘ Φx)
      ((fderiv ℝ (fun y ↦ J (z,y)) (Φx x)).comp c) x
    exact hJ.hasFDerivAt.comp x hΦx
  have hXx : HasFDerivAt Xx X' x := by
    change HasFDerivAt ((fun y ↦ X (z,y)) ∘ Φx)
      ((fderiv ℝ (fun y ↦ X (z,y)) (Φx x)).comp c) x
    exact hX.hasFDerivAt.comp x hΦx
  have hD : HasFDerivAt D D' x :=
    (hasFDerivAt_chartBaseFDeriv_fibre hΦ).differentiableAt.hasFDerivAt
  have hdir (a : Z) : HasFDerivAt (fun q ↦ D q a) (D'.flip a) x := by
    simpa only [ContinuousLinearMap.comp_zero, zero_add] using
      hD.clm_apply (hasFDerivAt_const a x)
  have hVel : HasFDerivAt (fun q ↦ D q dt - Xx q) (D'.flip dt - X') x :=
    (hdir dt).sub hXx
  have hR : HasFDerivAt (fun q ↦ spatialContinuationResidual Φ J X ds dt z q)
      (D'.flip ds + (Jx x).comp (D'.flip dt - X') + J'.flip (D x dt - Xx x)) x := by
    have h := (hdir ds).add (hJx.clm_apply hVel)
    have he : ((fun q ↦ D q ds) + fun q ↦ Jx q (D q dt - Xx q)) =
        fun q ↦ spatialContinuationResidual Φ J X ds dt z q := by
      funext q
      rfl
    rw [← he]
    simpa only [add_assoc] using h
  have h := (hH.hasFDerivAt.clm_apply hR).fderiv
  rw [h]
  simp only [add_apply, sub_apply,
    ContinuousLinearMap.comp_apply, ContinuousLinearMap.flip_apply, hzero, map_zero, add_zero,
    Jx, Xx, Φx, J', X', D, D', c]
  rw [← chart_mixed_fderiv_eq hΦ ds v, ← chart_mixed_fderiv_eq hΦ dt v]
  congr 1
  abel

end JainFirst.Pairwise.NativeSelectedContinuationFredholm
