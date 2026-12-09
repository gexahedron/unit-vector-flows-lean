module

public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored
public import JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
import all JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation

/-!
# The weak equation of every restored continuation zero

The centre of the retained continuation breaking tube need not solve its
equation. The physical centre offset is kept in the completed section.
Every zero in the full original coordinate region therefore satisfies the
original weak Cauchy--Riemann equation in the same tube, at the same weight.
No smoothness, native-strip membership or new choice of centre is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationBreakingFrames

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F} {centre : C(Square, M)}
  (W : FramedSectionAt K δ lower upper lowerBrane upperBrane input output A centre)

/-- The literal restored section, including its original centre offset,
has the weak physical equation at every regional zero. -/
theorem FramedSectionAt.zero_isWeakCauchyRiemannOn
    (hδ : 0 ≤ δ) {b : StripW1p δ W.planes 4}
    (hb : b ∈ W.tube.region) (hZero : W.sectionMap b = 0) :
    IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z v ↦ A.principal (W.background (z.re, z.im), v))
      (fun z v ↦ -A.zeroth (W.background (z.re, z.im), v))
      (fun z ↦ W.tube.fullBoundedValue b (z.re, z.im)) := by
  apply W.tube.spatialOffsetSection_zero_isWeakCauchyRiemannOn
    W.background A.domain A.domain_open A.principal A.zeroth
    (A.principal_smooth.mono (prod_mono subset_rfl (ball_subset_ball W.tube_radius.le)))
    (A.zeroth_smooth.mono (prod_mono subset_rfl (ball_subset_ball W.tube_radius.le)))
    W.offset W.offset_ae hδ W.background_mem_domain b hb
  rw [SpatialStripTube.spatialOffsetSection, add_comm]
  exact (W.section_eq b).symm.trans hZero

end JainFirst.Unconditional.ContinuationBreakingFrames

