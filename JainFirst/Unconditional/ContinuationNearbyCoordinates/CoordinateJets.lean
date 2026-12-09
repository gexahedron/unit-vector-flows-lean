module

public import JainFirst.Native.StripAnalysis.CoordinateJetControl
public import JainFirst.Floer.V4.PairExistence.SpatialStripDecayingState
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives

/-!
# Weighted recovery in the same continuation tube

The physical inverse coordinates, their actual two boundary traces, and their
weighted first jets determine a state in the original `StripW1p` completion.
Only the values of the coordinates need to be small. Their weighted norm is
neither assumed to be small nor bounded by the native C⁰ distance.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationNearbyCoordinates

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Native.StripAnalysis JainFirst.StripGluing.Sobolev

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {X H M : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [FiniteDimensional ℝ X] [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ X}

/-- Recover the identical compactified map in the original weighted source.
The smooth representative has the given literal coordinate values everywhere
on the closed strip, and the bound concerns its continuous values only. -/
theorem exists_weighted_state_of_coordinates
    (T : SpatialStripTube I (M := M) δ planes) (_hδ : 0 ≤ δ)
    (w : C(ChordInterval × ChordInterval, M)) (ξ : Point → X)
    (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hplanes : ∀ s : ℝ, ξ (s, 0) ∈ planes false s ∧ ξ (s, 1) ∈ planes true s)
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    {e : Point → A} (he : MemLp (stripJet δ e) 4 μ) {K : ℝ}
    (hjet : ∀ z ∈ Floer.closedStrip, ‖stripJet δ ξ z‖ ≤ K * ‖stripJet δ e z‖)
    {η : ℝ} (hη : 0 ≤ η) (hηr : η < T.radius)
    (hvalue : ∀ z ∈ Floer.closedStrip, ‖ξ z‖ ≤ η)
    (hmap : ∀ z ∈ Floer.closedStrip, T.tube (z, ξ z) = stripMap w z) :
    ∃ b : StripW1p δ planes 4,
      b ∈ T.region ∧ b ∈ T.core ∧ T.map b = w ∧
      ‖T.fullBoundedValue b‖ ≤ η ∧
      (∀ z ∈ Floer.closedStrip, T.fullBoundedValue b z = ξ z) := by
  obtain ⟨b, hbJet, _⟩ := exists_stripW1p_of_coordinateJet_bound
    δ planes 4 (by norm_num) ξ hξ hplanes he hjet
  have hbValue : ‖T.fullBoundedValue b‖ ≤ η := by
    apply (BoundedContinuousFunction.norm_le hη).mpr
    intro z
    rw [T.fullBoundedValue_apply, T.value_smooth ξ b hξ hbJet]
    exact hvalue _ (closedStripValuePoint z).property
  have hbRegion : b ∈ T.region := by
    rw [T.region_eq_fullBoundedValue_preimage]
    change T.fullBoundedValue b ∈ ball (0 : (Point →ᵇ X)) T.radius
    exact mem_ball_zero_iff.mpr (hbValue.trans_lt hηr)
  have hbCore : b ∈ T.core := by
    change b ∈ T.valueTube.region ∩ range (representedInclusion δ planes)
    exact ⟨hbRegion, ⟨⟨(ξ, b), hξ, hbJet⟩, rfl⟩⟩
  exact ⟨b, hbRegion, hbCore,
    T.map_eq_of_smooth_representative b hbRegion ξ hξ hbJet w hmap,
    hbValue, fun z hz ↦ T.fullBoundedValue_smooth ξ b hξ hbJet hz⟩

end JainFirst.Unconditional.ContinuationNearbyCoordinates
