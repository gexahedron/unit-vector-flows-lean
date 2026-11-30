module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeFrameJetBound
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialFrameTrace
public import JainFirst.Native.StripAnalysis.FibreGaugeIndex
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Actual bounded frame maps for the retained generic strip witness

The original off-center state and a centered chart at the same physical
strip have inverse maps on the original weighted domain and target.
-/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label} {Collar : Set (Dart E → UnitSphere)}
  {A : RoundGraphRelativeHilbertPair G φ X Y Collar} {a : HilbertParameters}
  {input output : HamiltonianChord (A.data a) (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
  {u : Strip (A.data a) input output} {δ : ℝ}
  (r : RoundGraphRelativeStripRegular G φ A a u δ)

local notation "v" => HeightGraphStripMap.ofStrip G X Y u
local notation "v₀" => HeightGraphStripMap.ofStrip G X Y r.reference
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "Point" => (ℝ × ℝ)
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "ξ" => r.chart.tube.fullBoundedValue r.coordinate
local notation "P" => roundGraphSpatialPlanes G φ v₀ r.chart.transport
local notation "Br" b => graphBranes G φ (V2.decoration b)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (T' : StripProductTransport
    (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)))
  (S' : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
    (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T'))

local notation "Q" => roundGraphSpatialPlanes G φ v T'
local notation "ξ'" => S'.fullBoundedValue 0
local notation "F" => roundGraphSpatialFrameChange G φ v₀ v r.chart.transport T' ξ ξ'
local notation "H" => roundGraphSpatialFrameChange G φ v v₀ T' r.chart.transport ξ' ξ

/-- The retained native genericity witness gives actual inverse bounded
frame fields preserving both moving boundary planes. -/
theorem RoundGraphRelativeStripRegular.exists_frameMaps
    (hTube' : S'.compactTube = roundGraphSpatialCompactTube G φ v T')
    (hMap' : S'.map 0 = u.map)
    (hTrace' : ∀ (side : Bool) (s : ℝ)
      (x : TangentSpace (sphereProductModel (Dart E))
        (stripMap (S'.map 0) (s, if side then 1 else 0))),
      S'.frame 0 (s, if side then 1 else 0) x ∈ Q side s ↔
        (Br (if side then Y else X)).TangentAt
          (stripMap (S'.map 0) (s, if side then 1 else 0)) x)
    (background' : Point →ᵇ Jets)
    (hJet' : ∀ z ∈ closedStrip, background' z = roundGraphSpatialJetAt G φ v T' z) :
    ∃ forward : StripFibreMap P Q, ∃ reverse : StripFibreMap Q P,
      forward.toFun = F ∧ reverse.toFun = H ∧
      (∀ z ∈ closedStrip, ∀ x, reverse.toFun z (forward.toFun z x) = x) ∧
      (∀ z ∈ closedStrip, ∀ x, forward.toFun z (reverse.toFun z x) = x) := by
  obtain ⟨hDom, hDom', ⟨hSmooth, hValue, hJet⟩, ⟨hSmooth', hValue', hJetInv⟩⟩ :=
    r.frameChange_memLp G φ T' S' background' hJet'
  have hb := r.chart.tube.core_subset_region r.coordinate_core
  have hc := S'.core_subset_region S'.zero_mem_core
  have hMap : r.chart.tube.map r.coordinate = S'.map 0 := r.actual_map.trans hMap'.symm
  have hTrace : ∀ (side : Bool) (s : ℝ)
      (x : TangentSpace (sphereProductModel (Dart E))
        (stripMap (r.chart.tube.map r.coordinate) (s, if side then 1 else 0))),
      r.chart.tube.frame r.coordinate (s, if side then 1 else 0) x ∈ P side s ↔
        (Br (if side then Y else X)).TangentAt
          (stripMap (r.chart.tube.map r.coordinate) (s, if side then 1 else 0)) x := by
    rcases r.chart.section_realized with ⟨_, _, _, _, _, _, _, _, _, _, hLower, hUpper, _, _, _⟩
    intro side s x
    cases side
    · exact hLower r.coordinate r.coordinate_core s x
    · exact hUpper r.coordinate r.coordinate_core s x
  let forward : StripFibreMap P Q :=
    { toFun := F
      smooth := hSmooth
      valueBound := hValue
      jetBound := hJet
      mapsPlanes := fun s ↦ ⟨fun x hx ↦ roundGraphSpatialFrameChange_maps_planes
          G φ v₀ v r.chart.transport T' r.chart.tube S' r.chart.tube_literal hTube'
          r.coordinate 0 hb hc hMap hTrace hTrace' hDom' false s x hx,
        fun x hx ↦ roundGraphSpatialFrameChange_maps_planes
          G φ v₀ v r.chart.transport T' r.chart.tube S' r.chart.tube_literal hTube'
          r.coordinate 0 hb hc hMap hTrace hTrace' hDom' true s x hx⟩ }
  let reverse : StripFibreMap Q P :=
    { toFun := H
      smooth := hSmooth'
      valueBound := hValue'
      jetBound := hJetInv
      mapsPlanes := fun s ↦ ⟨fun x hx ↦ roundGraphSpatialFrameChange_maps_planes
          G φ v v₀ T' r.chart.transport S' r.chart.tube hTube' r.chart.tube_literal
          0 r.coordinate hc hb hMap.symm hTrace' hTrace hDom false s x hx,
        fun x hx ↦ roundGraphSpatialFrameChange_maps_planes
          G φ v v₀ T' r.chart.transport S' r.chart.tube hTube' r.chart.tube_literal
          0 r.coordinate hc hb hMap.symm hTrace' hTrace hDom true s x hx⟩ }
  refine ⟨forward, reverse, rfl, rfl, ?_, ?_⟩
  · intro z hz x
    exact roundGraphSpatialFrameChange_leftInverse G φ v₀ v r.chart.transport T'
      r.chart.tube S' r.chart.tube_literal hTube' r.coordinate 0 hb hc hMap
      hz (hDom z hz) (hDom' z hz) x
  · intro z hz x
    exact roundGraphSpatialFrameChange_leftInverse G φ v v₀ T' r.chart.transport
      S' r.chart.tube hTube' r.chart.tube_literal 0 r.coordinate hc hb hMap.symm
      hz (hDom' z hz) (hDom z hz) x

end JainFirst.Floer.V4
