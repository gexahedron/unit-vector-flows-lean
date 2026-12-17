module

public import JainFirst.Unconditional.ContinuationNearbyCoordinates.UniformInverse
public import JainFirst.Unconditional.ContinuationBreakingFrames.Interfaces
import all JainFirst.Floer.V4.PairExistence.CompactFiberDerivative

/-! The retained compact coefficients carry the actual tangent hypothesis of
uniform inverse recovery; the existing frame and readout are kept unchanged. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff Manifold

namespace JainFirst.Unconditional.ContinuationNearbyCoordinates

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option linter.unusedSectionVars false

variable {Z E W H M : Type}
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- The centre/vertical-derivative readback of the fixed coefficients identifies
the actual native tangent frame required by uniform native inverse recovery.
For compact admissible families the premise is exactly `readout_centre` after
`frameFeature_eq`; it does not assert an inverse or nearby-point surjectivity. -/
theorem actualReadout_of_fixedCoefficients
    {i : SmoothEmbedding I 𝓘(ℝ, W) ∞ M W}
    (A : FixedCoefficients i Z)
    (hcentre : ∀ a ∈ A.featureSet,
      A.readout (a, 0) = (A.frameFeature a).2.1 ∧
        (fderiv ℝ A.readout (a, 0)).comp (ContinuousLinearMap.inr ℝ Z E) =
          (A.frameFeature a).2.2) :
    ∀ a ∈ A.featureSet, ∃ x : M, A.readout (a, 0) = i x ∧
      ∃ e : E ≃L[ℝ] TangentSpace I x,
        fiberDerivative A.readout (a, 0) =
          (mfderiv I 𝓘(ℝ, W) i x).comp e.toContinuousLinearMap := by
  intro a ha
  obtain ⟨x, hx, e, he⟩ := A.featureSet_actual a ha
  refine ⟨x, (hcentre a ha).1.trans hx.symm, e, ?_⟩
  change (fderiv ℝ A.readout (a, 0)).comp (ContinuousLinearMap.inr ℝ Z E) = _
  rw [(hcentre a ha).2]
  exact ContinuousLinearMap.ext he

end JainFirst.Unconditional.ContinuationNearbyCoordinates
