module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeCoordinateJets
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialFrameJetBound
import all JainFirst.Floer.V4.PairExistence.RoundGraphSpatialCoefficients
import all JainFirst.Floer.Strip

/-! Bounded frame changes from the original relative chart to a centered chart. -/

public noncomputable section

open Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis
open JainFirst.Native.Slice.Block (stripFibreJetField)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4700000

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
local notation "χ" => roundGraphSpatialFeatureMap G φ v₀ r.chart.transport
local notation "μ" => (volume.restrict openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (T' : StripProductTransport
    (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)))
  (S' : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
    (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T'))

local notation "ξ'" => S'.fullBoundedValue 0
local notation "χ'" => roundGraphSpatialFeatureMap G φ v T'
local notation "M" => roundGraphSpatialFrameChange G φ v₀ v r.chart.transport T' ξ ξ'
local notation "M'" => roundGraphSpatialFrameChange G φ v v₀ T' r.chart.transport ξ' ξ

/-- Both directions of the actual transition have smooth bounded value
and first-jet symbols, with literal coefficient-domain membership at
both states. The original state is anywhere in the retained smooth core. -/
theorem RoundGraphRelativeStripRegular.frameChange_memLp
    (background' : Point →ᵇ Jets)
    (hJet' : ∀ z ∈ closedStrip, background' z = roundGraphSpatialJetAt G φ v T' z) :
    (∀ z ∈ closedStrip, (χ z, ξ z) ∈ roundGraphSpatialCoefficientDomain G φ v₀) ∧
    (∀ z ∈ closedStrip, (χ' z, ξ' z) ∈ roundGraphSpatialCoefficientDomain G φ v) ∧
    (ContDiffOn ℝ ∞ M closedStrip ∧ MemLp M ∞ μ ∧ MemLp (stripFibreJetField M) ∞ μ) ∧
    (ContDiffOn ℝ ∞ M' closedStrip ∧ MemLp M' ∞ μ ∧ MemLp (stripFibreJetField M') ∞ μ) := by
  obtain ⟨hξ, hξB⟩ := r.exists_coordinateFirstJet_bound G φ T' background' hJet'
  obtain ⟨K, hK, hDom, hRange⟩ := exists_roundGraphSpatial_fullBoundedValue_compactDomain
    G φ v₀ r.chart.transport r.chart.tube r.coordinate
    (r.chart.tube.core_subset_region r.coordinate_core)
    r.chart.background r.chart.background_jet r.chart.features r.chart.background_mem r.chart.domain
  let K' : Set (RoundGraphSpatialFeature E × Fibre) :=
    range (roundGraphSpatialFeatures G φ v T') ×ˢ {(0 : Fibre)}
  have hK' : IsCompact K' :=
    (isCompact_range (roundGraphSpatialFeatures G φ v T').continuous).prod isCompact_singleton
  obtain ⟨U', ρ, _, hρ, hU', hProduct⟩ := exists_roundGraphSpatialCoefficientDomain G φ v T'
  have hDom' : K' ⊆ roundGraphSpatialCoefficientDomain G φ v := by
    rintro ⟨q, x⟩ ⟨hq, hx⟩
    have hEq : x = 0 := hx
    subst x
    exact hProduct ⟨hU' hq, mem_ball_self hρ⟩
  have hZero : ξ' = 0 := map_zero _
  have hRange' : MapsTo (fun z : Point ↦ (χ' z, ξ' z)) closedStrip K' := by
    intro z _
    rw [hZero]
    exact ⟨mem_range_self (stripParameter z.1, chordParameter z.2), mem_singleton _⟩
  have hξ' : ContDiffOn ℝ ∞ ξ' closedStrip := by
    rw [hZero]
    exact contDiff_const.contDiffOn
  have hξB' : ∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip, ‖fderivWithin ℝ ξ' closedStrip z‖ ≤ C := by
    refine ⟨0, le_rfl, fun z _ ↦ ?_⟩
    simp [hZero]
  exact ⟨fun _ hz ↦ hDom (hRange hz), fun _ hz ↦ hDom' (hRange' hz),
    roundGraphSpatialFrameChange_memLp G φ v₀ v r.chart.transport T' ξ ξ' hξ hξ'
      r.chart.background background' r.chart.background_jet hJet' hK hK' hDom' hRange hRange' hξB hξB',
    roundGraphSpatialFrameChange_memLp G φ v v₀ T' r.chart.transport ξ' ξ hξ' hξ
      background' r.chart.background hJet' r.chart.background_jet hK' hK hDom hRange' hRange hξB' hξB⟩

end JainFirst.Floer.V4
