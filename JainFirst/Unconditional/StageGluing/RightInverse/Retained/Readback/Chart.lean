module

public import JainFirst.Analysis.SpatialChartCRDifferential
public import JainFirst.Native.StripAnalysis.CoordinateChangeEstimates
public import JainFirst.Native.BlockF2ActualEndCoefficients
import all JainFirst.Analysis.SpatialChartMixedDifferential
import all JainFirst.Native.StripAnalysis.CoordinateChangeEstimates
import all JainFirst.Native.StripAnalysis.FibreDefect
import all JainFirst.Native.BlockF2ActualEndCoefficients
import all JainFirst.Native.BlockF2ClosedCore
import Mathlib.Analysis.Calculus.FDeriv.CompCLM
import TauCeti.Analysis.Calculus.ContinuousLinearMapInverse

/-!
# Fibre derivative of the chart residual off a zero (package C1, generic part)

The published identities `fderiv_spatialChartCRResidual_in_frame`,
`fderiv_spatialChartCRResidual_in_inverseFrame` (`Analysis/SpatialChartCRDifferential.lean`) and
`fderiv_spatialStripCRResidual_eq_pullbackZerothOrder`
(`Native/StripAnalysis/SpatialStripCRFrameTransition.lean`) assume that the chart residual vanishes
at the point. Without that hypothesis the product rule keeps one more term: the derivative of the
frame applied to the residual. These are the same identities with that term kept exactly.
-/

public noncomputable section

open Function
open scoped ContDiff

namespace JainFirst.Unconditional.StageGluing.RightInverse.Retained.Readback

open JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripChartZerothOrder stripClosed_mem_nhds)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

/-- **Product rule off a zero.** The fibre derivative of the chart residual read in a
differentiable frame `H` is the published zero-residual expression plus the derivative of the
frame applied to the residual itself. -/
theorem fderiv_spatialChartCRResidual_in_frame_add {Z V W : Type} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] {Φ : Z × V → W} {A : W → W →L[ℝ] W} {H : Z × V → W →L[ℝ] V} {z : Z} {x : V}
    (hΦ : ContDiffAt ℝ 2 Φ (z, x)) (hA : DifferentiableAt ℝ A (Φ (z, x)))
    (hH : DifferentiableAt ℝ (fun q ↦ H (z, q)) x) (ds dt : Z) (v : V) :
    fderiv ℝ (fun y ↦ H (z, y) (spatialChartCRResidual Φ A ds dt z y)) x v =
      H (z, x) (fderiv ℝ A (Φ (z, x)) (chartFibreFDeriv Φ z x v)
        (chartBaseFDeriv Φ z x dt) +
        fderiv ℝ (fun w ↦ chartFibreFDeriv Φ w x) z ds v +
        A (Φ (z, x)) (fderiv ℝ (fun w ↦ chartFibreFDeriv Φ w x) z dt v)) +
      fderiv ℝ (fun q ↦ H (z, q)) x v (spatialChartCRResidual Φ A ds dt z x) := by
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
  simp only [add_apply, ContinuousLinearMap.comp_apply,
    ContinuousLinearMap.flip_apply, J, Φx, J', D, D', Function.comp_apply]
  rw [← chart_mixed_fderiv_eq hΦ ds v, ← chart_mixed_fderiv_eq hΦ dt v]
  congr 2
  abel

/-- **Inverse fibre frame off a zero.** The same with `H = (∂ₓΦ)⁻¹` at an invertible fibre. -/
theorem fderiv_spatialChartCRResidual_in_inverseFrame_add {Z V W : Type} [NormedAddCommGroup Z]
    [NormedSpace ℝ Z] [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
    [NormedSpace ℝ W] [CompleteSpace V] {Φ : Z × V → W} {A : W → W →L[ℝ] W} {z : Z} {x : V}
    (hΦ : ContDiffAt ℝ 2 Φ (z, x)) (hA : DifferentiableAt ℝ A (Φ (z, x)))
    (hInv : (chartFibreFDeriv Φ z x).IsInvertible) (ds dt : Z) (v : V) :
    fderiv ℝ (fun y ↦ (chartFibreFDeriv Φ z y).inverse
      (spatialChartCRResidual Φ A ds dt z y)) x v =
      (chartFibreFDeriv Φ z x).inverse (fderiv ℝ A (Φ (z, x)) (chartFibreFDeriv Φ z x v)
        (chartBaseFDeriv Φ z x dt) +
        fderiv ℝ (fun w ↦ chartFibreFDeriv Φ w x) z ds v +
        A (Φ (z, x)) (fderiv ℝ (fun w ↦ chartFibreFDeriv Φ w x) z dt v)) +
      fderiv ℝ (fun y ↦ (chartFibreFDeriv Φ z y).inverse) x v
        (spatialChartCRResidual Φ A ds dt z x) := by
  have hf : ContDiffAt ℝ 2 (fun q : V ↦ Φ (z, q)) x :=
    hΦ.comp x (contDiffAt_const.prodMk contDiffAt_id)
  have hd : DifferentiableAt ℝ (fun q ↦ chartFibreFDeriv Φ z q) x :=
    (hf.fderiv_right (m := 1) (by norm_num)).differentiableAt one_ne_zero
  exact fderiv_spatialChartCRResidual_in_frame_add
    (H := fun q ↦ (chartFibreFDeriv Φ q.1 q.2).inverse) hΦ hA
    (hd.clm_inverse_of_completeSpace hInv) ds dt v

/-- **Strip coefficient off a zero.** On the open strip, the fibre derivative of the chart
residual in the inverse fibre frame is the native pulled-back zeroth-order coefficient plus the
exact correction `v ↦ (∂ₓ (∂ₓΦ(z,x))⁻¹ v)(r)`, `r` the chart residual at `(z, 0)`. -/
theorem fderiv_spatialStripCRResidual_eq_pullbackZerothOrder_add {V : Type}
    [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
    {Φ : (ℝ × ℝ) × V → V} {A : V → V →L[ℝ] V} {z : ℝ × ℝ}
    (hz : z ∈ JainFirst.Floer.openStrip) (hΦ : ContDiffAt ℝ 2 Φ (z, 0))
    (hA : DifferentiableAt ℝ A (Φ (z, 0)))
    (hInv : (chartFibreFDeriv Φ z 0).IsInvertible) :
    let G := fun w ↦ chartFibreFDeriv Φ w 0
    let H := fun w ↦ (G w).inverse
    let w := fun w : ℝ × ℝ ↦ Φ (w, 0)
    let J := A ∘ w
    let S := stripChartZerothOrder A w
    fderiv ℝ (fun x ↦ (chartFibreFDeriv Φ z x).inverse
        (spatialChartCRResidual Φ A (1, 0) (0, 1) z x)) 0 =
      stripPullbackZerothOrder G H J S z +
        (fderiv ℝ (fun x ↦ (chartFibreFDeriv Φ z x).inverse) 0).flip
          (spatialChartCRResidual Φ A (1, 0) (0, 1) z 0) := by
  dsimp only
  apply ContinuousLinearMap.ext
  intro v
  have h := fderiv_spatialChartCRResidual_in_inverseFrame_add hΦ hA hInv (1, 0) (0, 1) v
  rw [add_apply, ContinuousLinearMap.flip_apply]
  simpa only [stripPullbackZerothOrder, stripFibreCRCorrection, Pi.zero_apply,
    ContinuousLinearMap.comp_zero, sub_zero, ContinuousLinearMap.comp_apply,
    add_apply, Function.comp_apply, stripChartZerothOrder,
    ContinuousLinearMap.apply_apply, chartBaseFDeriv,
    fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)] using h

end JainFirst.Unconditional.StageGluing.RightInverse.Retained.Readback
