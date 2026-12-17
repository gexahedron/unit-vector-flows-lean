module

public import JainFirst.Unconditional.ContinuationBreakingIndex.NativeTube
import all JainFirst.Floer.V4.PairExistence.StationaryStripTube

/-!
# Restricting the local radius of a realized native tube

This changes only the open coordinate radius of the newly centered local chart.
It preserves its completed source, original growing weight, boundary planes,
physical maps, and actual frames.  It does not replace the original pregluing
family's retained source region or change any corrected state in that region.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "State" => StripW1p δ planes 4

variable (T : SpatialStripTube I (M := M) δ planes)

/-- Restrict the local fibre radius while retaining every original physical
chart, frame, and completed-state datum. -/
def shrink (r : ℝ) (hr : 0 < r) (hrT : r ≤ T.radius) :
    SpatialStripTube I (M := M) δ planes where
  value := T.value
  value_smooth := T.value_smooth
  radius := r
  radius_pos := hr
  tube := T.tube
  compactTube := T.compactTube
  compactTube_continuous := T.compactTube_continuous.mono
    (prod_mono (Subset.refl _) (ball_subset_ball hrT))
  compactTube_pullback := T.compactTube_pullback
  tube_smooth := T.tube_smooth.mono (prod_mono (Subset.refl _) (ball_subset_ball hrT))
  tube_injective z := (T.tube_injective z).mono (ball_subset_ball hrT)
  tube_frame z x hx := T.tube_frame z x (ball_subset_ball hrT hx)
  tube_frame_symm z x hx a := T.tube_frame_symm z x (ball_subset_ball hrT hx) a

@[simp] theorem shrink_value (r : ℝ) (hr : 0 < r) (hrT : r ≤ T.radius) :
    (T.shrink r hr hrT).value = T.value := rfl

@[simp] theorem shrink_radius (r : ℝ) (hr : 0 < r) (hrT : r ≤ T.radius) :
    (T.shrink r hr hrT).radius = r := rfl

/-- The smaller local region lies inside the retained original region. -/
theorem shrink_region_subset (r : ℝ) (hr : 0 < r) (hrT : r ≤ T.radius) :
    (T.shrink r hr hrT).region ⊆ T.region := fun _ hx ↦ hx.trans_le hrT

/-- Smooth-core membership has precisely the original meaning on the restricted
region.  No new smooth representative is chosen. -/
theorem shrink_core_iff (r : ℝ) (hr : 0 < r) (hrT : r ≤ T.radius)
    {x : State} (hx : x ∈ (T.shrink r hr hrT).region) :
    x ∈ (T.shrink r hr hrT).core ↔ x ∈ T.core :=
  ⟨fun h ↦ ⟨T.shrink_region_subset r hr hrT h.1, h.2⟩, fun h ↦ ⟨hx, h.2⟩⟩

/-- Compactified coordinate values are literally retained on the smaller region. -/
theorem shrink_compactValues (r : ℝ) (hr : 0 < r) (hrT : r ≤ T.radius)
    {x : State} (hx : x ∈ (T.shrink r hr hrT).region) :
    (T.shrink r hr hrT).compactValues x = T.compactValues x := by
  have hxT := T.shrink_region_subset r hr hrT hx
  change x ∈ T.valueTube.region at hxT
  change x ∈ (T.shrink r hr hrT).valueTube.region at hx
  ext q
  change (T.shrink r hr hrT).valueTube.compactValues x q = T.valueTube.compactValues x q
  rw [StripValueTube.compactValues, ite_eq_left hx, StripValueTube.compactValues,
    ite_eq_left hxT]

/-- The physical map on the whole compactified square is unchanged. -/
theorem shrink_map (r : ℝ) (hr : 0 < r) (hrT : r ≤ T.radius)
    {x : State} (hx : x ∈ (T.shrink r hr hrT).region) :
    (T.shrink r hr hrT).map x = T.map x := by
  ext q
  change T.compactTube (q, (T.shrink r hr hrT).compactValues x q) =
    T.compactTube (q, T.compactValues x q)
  rw [T.shrink_compactValues r hr hrT hx]

@[simp] theorem shrink_map_zero (r : ℝ) (hr : 0 < r) (hrT : r ≤ T.radius) :
    (T.shrink r hr hrT).map 0 = T.map 0 :=
  T.shrink_map r hr hrT (T.shrink r hr hrT).zero_mem_region

/-- The actual fibre frame is unchanged at every finite closed-strip point. -/
theorem shrink_frame (r : ℝ) (hr : 0 < r) (hrT : r ≤ T.radius)
    {x : State} (hx : x ∈ (T.shrink r hr hrT).region)
    {z : Point} (hz : z ∈ closedStrip) :
    ((T.shrink r hr hrT).frame x z : E ≃L[ℝ] E) = T.frame x z := by
  rw [(T.shrink r hr hrT).frame_eq_tubeFrame hx hz,
    T.frame_eq_tubeFrame (T.shrink_region_subset r hr hrT hx) hz]
  rfl

end JainFirst.NativeInterface.V2.SpatialStripTube
