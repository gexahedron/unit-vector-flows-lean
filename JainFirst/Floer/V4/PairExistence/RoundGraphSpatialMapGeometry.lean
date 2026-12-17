module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialBoundarySupport
public import JainFirst.Floer.V4.Cards.Generators
import all JainFirst.Native.SliceStationaryStrips
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.NativeInterface.V2.Application

/-! The actual ends and complete compactified boundary of every regional tube state. -/

public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))
  {δ : ℝ} (S : SpatialStripTube (sphereProductModel (Dart E))
    (M := Dart E → UnitSphere) δ (roundGraphSpatialPlanes G φ u T))

local notation "Planes" => roundGraphSpatialPlanes G φ u T

/-- Removing a completed displacement at either infinite end preserves
the literal compactified reference values. -/
theorem roundGraphSpatialTube_map_ends
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    (b : StripW1p δ Planes 4) (t : ChordInterval) :
    S.map b (chordStart, t) = u.map (chordStart, t) ∧
      S.map b (chordFinish, t) = u.map (chordFinish, t) := by
  constructor
  · rw [S.map_at_start, hTube, roundGraphSpatialCompactTube_zero]
  · rw [S.map_at_finish, hTube, roundGraphSpatialCompactTube_zero]

/-- The physical boundary constraint extends to the two corners by
continuity and closedness of the actual graph support. -/
theorem roundGraphSpatialTube_map_compact_boundary
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    (hδ : 0 ≤ δ) {b : StripW1p δ Planes 4} (hb : b ∈ S.region)
    (side : Bool) (s : ChordInterval) :
    S.map b (s, if side then chordFinish else chordStart) ∈
      V2.decoratedLabels G (if side then Y else X) := by
  let K : Set ChordInterval := {s | S.map b (s, if side then chordFinish else chordStart) ∈
    V2.decoratedLabels G (if side then Y else X)}
  have hK : IsClosed K :=
    (isClosed_decoratedLabels G _).preimage
      ((S.map b).continuous.comp (continuous_id.prodMk continuous_const))
  have hr : range stripParameter ⊆ K := by
    rintro _ ⟨a, rfl⟩
    have h := roundGraphSpatialTube_map_boundary_support G φ u T S hTube hδ hb side a
    rw [graphBranes_support] at h
    change S.map b (stripParameter a, if side then chordFinish else chordStart) ∈
      V2.decoratedLabels G (if side then Y else X)
    cases side <;> simpa [stripMap, chordParameter] using h
  exact closure_minimal hr hK (Native.Slice.Block.denseRange_stripParameter s)

end JainFirst.Floer.V4
