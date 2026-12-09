module

public import JainFirst.Unconditional.ContinuationBreakingIndex.RightInverse
public import JainFirst.Unconditional.ContinuationBreakingNonlinear.Core

/-!
# Index one at small states of the original continuation preglues

This is the actual-section attachment of the quantitative slice argument.
The operator is the derivative of the supplied `FramedSectionAt.sectionMap`,
with its original weighted source, physical datum, boundary tracks and
generally nonzero centre residual.  Its existing uniform quadratic estimate
provides the derivative bound; no new estimate or Fredholm premise is added.

This file concerns that exact completed operator.  Identifying it with the
index in the retained native continuation atlas is a separate geometric
attachment, not a consequence of merely having the same zero map.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationBreakingIndex

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationBreakingNonlinear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {X H M Amb : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × ((ℝ × ℝ) →L[ℝ] F))]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F}
  {centre : C(ChordInterval × ChordInterval, M)}

/-- The derivative at a small state of the supplied original continuation
section is Fredholm of full index one.  The phase and its inverse are those
of the same source restriction at the centre; all nonlinear control is
derived from the existing fixed coefficient data. -/
theorem framedSection_index_one_of_small_state
    (S : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)
    (hδ : 0 ≤ δ)
    (phase : StripW1p δ S.planes 4 →L[ℝ] ℝ) (hPhase : Surjective phase)
    (Q : phase.ker ≃L[ℝ] StripLp (E := X) 4)
    (hQ : ∀ v : phase.ker, (fderiv ℝ S.sectionMap 0) v.val = Q v)
    {bound : ℝ} (hBound : ‖phase.ker.subtypeL.comp Q.symm.toContinuousLinearMap‖ ≤ bound)
    {x : StripW1p δ S.planes 4}
    (hx : ‖x‖ < fixedRemainderRadius A hδ)
    (hSmall : bound * (2 * fixedRemainderConstant A hδ * ‖x‖) < 1) :
    (fderiv ℝ S.sectionMap x).IsFredholm ∧ (fderiv ℝ S.sectionMap x).index = 1 := by
  let : CompleteSpace (StripW1p δ S.planes 4) := Submodule.topologicalClosure.completeSpace _
  have hxRegion : x ∈ S.tube.region :=
    framedSection_ball_subset_region S hδ (by
      simpa only [Metric.mem_closedBall, dist_zero_right] using hx.le)
  have hf : HasFDerivAt S.sectionMap (fderiv ℝ S.sectionMap x) x :=
    ((S.sectionMap_smooth.differentiableOn (by simp) x hxRegion).differentiableAt
      (S.tube.region_isOpen.mem_nhds hxRegion)).hasFDerivAt
  apply fredholm_index_one_of_quadratic_remainder_includedInverse S.sectionMap
    (fderiv ℝ S.sectionMap 0) (fderiv ℝ S.sectionMap x) phase hPhase Q hQ
    hBound (fixedRemainderConstant_nonneg A hδ)
  · intro u hu v hv
    exact framedSection_remainder_quadratic S hδ u hu v hv
  · exact hx
  · exact hf
  · exact hSmall

end JainFirst.Unconditional.ContinuationBreakingIndex
