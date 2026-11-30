module

public import JainFirst.Analysis.SpatialChartCRDifferential
public import JainFirst.Native.StripAnalysis.CoordinateChangeEstimates
public import JainFirst.Native.BlockF2ActualEndCoefficients
import all JainFirst.Native.StripAnalysis.CoordinateChangeEstimates
import all JainFirst.Native.StripAnalysis.FibreDefect
import all JainFirst.Native.BlockF2ActualEndCoefficients
import all JainFirst.Native.BlockF2ClosedCore

/-!
# Exact transition coefficient of the spatial native strip differential

On the open strip the two base derivatives are the ordinary derivatives of
the chart slices. The fibre derivative of the actual geometric residual is
the exact zeroth-order coefficient of the completed frame conversion.
-/

public noncomputable section

open JainFirst.Analysis
open scoped ContDiff

namespace JainFirst.Native.StripAnalysis

open JainFirst.Native.Slice.Block (stripChartZerothOrder stripClosed_mem_nhds)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {V : Type} [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

local notation "Point" => (ℝ × ℝ)
local notation "Endomorphism" => (V →L[ℝ] V)

/-- On the actual open strip, the fibre derivative in the inverse chart
Jacobian frame is precisely the native pulled-back zeroth-order coefficient. -/
theorem fderiv_spatialStripCRResidual_eq_pullbackZerothOrder
    {Φ : Point × V → V} {A : V → Endomorphism} {z : Point}
    (hz : z ∈ Floer.openStrip) (hΦ : ContDiffAt ℝ 2 Φ (z, 0))
    (hA : DifferentiableAt ℝ A (Φ (z, 0)))
    (hInv : (chartFibreFDeriv Φ z 0).IsInvertible)
    (hzero : spatialChartCRResidual Φ A (1, 0) (0, 1) z 0 = 0) :
    let G := fun w ↦ chartFibreFDeriv Φ w 0
    let H := fun w ↦ (G w).inverse
    let w := fun w : Point ↦ Φ (w, 0)
    let J := A ∘ w
    let S := stripChartZerothOrder A w
    fderiv ℝ (fun x ↦ (chartFibreFDeriv Φ z x).inverse
        (spatialChartCRResidual Φ A (1, 0) (0, 1) z x)) 0 =
      stripPullbackZerothOrder G H J S z := by
  dsimp only
  apply ContinuousLinearMap.ext
  intro v
  simpa only [stripPullbackZerothOrder, stripFibreCRCorrection, Pi.zero_apply,
    ContinuousLinearMap.comp_zero, sub_zero, ContinuousLinearMap.comp_apply, add_apply,
    Function.comp_apply, stripChartZerothOrder, ContinuousLinearMap.apply_apply,
    chartBaseFDeriv, fderivWithin_of_mem_nhds (stripClosed_mem_nhds hz)] using
    fderiv_spatialChartCRResidual_in_inverseFrame hΦ hA hInv (1, 0) (0, 1) hzero v

end JainFirst.Native.StripAnalysis
