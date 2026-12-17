module

public import JainFirst.Unconditional.MovingTotalHomotopy.Uniform
public import JainFirst.Unconditional.ContinuationBreakingFrames.Restored
public import JainFirst.Floer.V4.PairExistence.SpatialStripUniformValue
public import JainFirst.Unconditional.ContinuationBreakingTraces.Fixed

/-! A small corrected state stays uniformly close to its actual preglue. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.MovingTotalHomotopy

open JainFirst.Pairwise
  JainFirst.Floer.V4

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X] [FiniteDimensional ℝ X]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb] [FiniteDimensional ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F} {centre : C(Square, M)}

theorem native_value {planes : Bool → ℝ → Submodule ℝ X}
    (S : SpatialStripTube I (M := M) δ planes) {x : StripW1p δ planes 4}
    (hx : x ∈ S.region) {z : Point} (hz : z ∈ Floer.closedStrip) :
    stripMap (S.map x) z = S.tube (z,S.fullBoundedValue x z) := by
  rw [S.stripMap_eq_tube hx hz,S.fullBoundedValue_apply]
  exact congrArg (fun w : ClosedStripDomain ↦ S.tube (z,S.value x w))
    (Subtype.ext (closedStripValuePoint_coe hz)).symm

theorem uniform_correction (A : FixedCoefficients incl F) (hIso : Isometry incl)
    (hδ : 0 ≤ δ) {ε : ℝ} (hε : 0 < ε) :
    ∃ r > (0:ℝ), ∀ {K : ContinuationData form} {l h : ChordInterval → Set M}
      {L H' : ChordInterval → BraneData I M} {i o : C(ChordInterval,M)}
      {p : C(Square,M)} (W : FramedSectionAt K δ l h L H' i o A p)
      (x : StripW1p δ W.planes 4), x ∈ W.tube.region → ‖x‖ < r → dist (W.tube.map x) p < ε := by
  obtain ⟨r,hr,hd⟩ := compact_readout A.featureSet_compact A.readout_smooth.continuous (half_pos hε)
  obtain ⟨C,hC,hb⟩ := SpatialStripTube.exists_uniform_spatialStripTube_value_norm
    (E := X) («I» := I) (M := M) δ hδ
  refine ⟨r/C,div_pos hr hC,?_⟩
  intro K l h L H' i o p W x hx hx'
  refine compact_bound hε fun z hz ↦ ?_
  have hnorm := (W.tube.fullBoundedValue.le_of_opNorm_le (hb W.planes W.tube) x).trans_lt
    ((lt_div_iff₀' hC).mp hx')
  have hv := (W.tube.fullBoundedValue x).norm_coe_le_norm z
  have hball : W.tube.fullBoundedValue x z ∈ ball (0 : X) A.radius := by
    rw [← W.tube_radius,W.tube.fullBoundedValue_apply]
    exact W.tube.value_ball hx _
  have hh := hd (stripMap W.features z) (W.features_mem _) _ (hv.trans_lt hnorm)
  rw [W.readout_tube z hz _ hball,W.readout_tube z hz _ (mem_ball_self A.radius_pos),
    hIso.dist_eq] at hh
  have hc : stripMap p z = W.tube.tube (z,0) := by
    exact (congrArg (fun m ↦ stripMap m z) W.centre_map.symm).trans
      ((W.tube.map_zero (stripParameter z.1,chordParameter z.2)).trans
        (W.tube.compactTube_pullback z 0))
  rw [native_value W.tube hx hz,hc]
  exact hh

end JainFirst.Unconditional.MovingTotalHomotopy
