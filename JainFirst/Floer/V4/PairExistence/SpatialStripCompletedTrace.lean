module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundaryWeakChart
public import JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives

/-! The completed value reader preserves the original moving plane traces.
The physical nonlinear tube sends those traces to the two actual branes. -/

public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology ZeroAtInfty

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 3200000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "W" => StripW1p δ planes 4
local notation "time" side => (ite (side = true) (1 : ℝ) 0)

variable (S : SpatialStripTube I (M := M) δ planes)

theorem value_mem_movingPlane_of_region (hδ : 0 ≤ δ) {b : W} (hb : b ∈ S.region)
    (side : Bool) (s : ℝ) (hw : (s,time side) ∈ closedStrip) :
    S.value b ⟨(s,time side),hw⟩ ∈ planes side s := by
  obtain ⟨read,hread,hTrace⟩ := exists_growingStrip_vanishingRepresentative δ hδ planes
  have hEq : S.core ⊆ {b | S.value b = read b} := by
    intro c hc
    obtain ⟨ξ,hξ,hjet⟩ := S.core_realized hc
    apply ZeroAtInftyContinuousMap.ext
    intro w
    exact (S.value_smooth ξ c hξ hjet w).trans (hread ξ c hξ hjet w).symm
  have hClosed : IsClosed {b | S.value b = read b} := isClosed_eq S.value.continuous read.continuous
  have hbEq : S.value b = read b := closure_minimal hEq hClosed (S.region_subset_closure_core hb)
  rw [hbEq]
  exact hTrace b side s

/-- This is the actual nonlinear trace of the map of the completed state. -/
theorem stripMap_mem_originalTrace_of_region (hδ : 0 ≤ δ) {b : W} (hb : b ∈ S.region)
    (L : Bool → Set M)
    (hTubeTrace : ∀ side s, ∀ x ∈ ball (0 : E) S.radius,
      x ∈ planes side s → S.tube ((s,time side),x) ∈ L side) (side : Bool) (s : ℝ) :
    stripMap (S.map b) (s,time side) ∈ L side := by
  have hw : (s,time side) ∈ closedStrip := by cases side <;> norm_num [closedStrip]
  rw [S.stripMap_eq_tube hb hw]
  exact hTubeTrace side s _ (S.value_ball hb _) (S.value_mem_movingPlane_of_region hδ hb side s hw)

end JainFirst.NativeInterface.V2.SpatialStripTube
