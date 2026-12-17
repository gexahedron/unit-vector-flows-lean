module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialStripTube
public import JainFirst.Floer.V4.PairExistence.StationaryStripRepresentatives
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.NativeInterface.V2.Application

/-!
# The two actual brane supports for every completed graph-chart state
-/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold ZeroAtInfty

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Planes" => roundGraphSpatialPlanes G φ u T
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)

variable {δ : ℝ}
variable (S : JainFirst.NativeInterface.V2.SpatialStripTube (sphereProductModel (Dart E))
  (M := Dart E → UnitSphere) δ (roundGraphSpatialPlanes G φ u T))
variable (hTube : SpatialStripTube.compactTube S = roundGraphSpatialCompactTube G φ u T)

include hTube in
/-- The literal compactified map of any completed state in the native
region lies on the true graph brane at each actual boundary point. -/
theorem roundGraphSpatialTube_map_boundary_support (hδ : 0 ≤ δ)
    {b : StripW1p δ Planes 4} (hb : b ∈ S.region) (side : Bool) (s : ℝ) :
    stripMap (S.map b) (s, if side then 1 else 0) ∈
      (graphBranes G φ (V2.decoration (if side then Y else X))).support := by
  obtain ⟨read, hread, hTrace⟩ := exists_growingStrip_vanishingRepresentative δ hδ Planes
  have hEq : S.core ⊆ {b | S.value b = read b} := by
    intro c hc
    obtain ⟨ξ, hξ, hjet⟩ := S.core_realized hc
    change S.value c = read c
    apply ZeroAtInftyContinuousMap.ext
    intro w
    exact (S.value_smooth ξ c hξ hjet w).trans (hread ξ c hξ hjet w).symm
  have hClosed : IsClosed {b | S.value b = read b} := isClosed_eq S.value.continuous read.continuous
  have hbEq : S.value b = read b :=
    closure_minimal hEq hClosed (S.region_subset_closure_core hb)
  let w : Point := (s, if side then 1 else 0)
  have hw : w ∈ closedStrip := by cases side <;> simp [w, closedStrip]
  have hq : ((stripParameter w.1, chordParameter w.2) : Square) =
      (stripParameter s, if side then chordFinish else chordStart) := by
    refine Prod.ext rfl ?_
    apply Subtype.ext
    cases side
    · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (show (0 : ℝ) ∈ Icc 0 1 by norm_num))
    · exact congrArg Subtype.val (projIcc_of_mem zero_le_one (show (1 : ℝ) ∈ Icc 0 1 by norm_num))
  have hd : S.value b ⟨w, hw⟩ ∈ Planes side s := by
    rw [hbEq]
    exact hTrace b side s
  change stripMap (S.map b) w ∈ _
  rw [S.stripMap_eq_tube hb hw, ← S.compactTube_pullback, hTube, hq]
  exact roundGraphSpatialCompactTube_boundary G φ u T side s _ hd

end JainFirst.Floer.V4
