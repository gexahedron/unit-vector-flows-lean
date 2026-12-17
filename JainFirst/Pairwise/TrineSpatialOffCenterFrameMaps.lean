module

public import JainFirst.Pairwise.TrineSpatialOffCenterRegularity
public import JainFirst.Pairwise.TrineSpatialCoordinateJets
public import JainFirst.Pairwise.TrineSpatialAmbientJetBound
public import JainFirst.Pairwise.TrineSpatialFrameJetBound
public import JainFirst.Pairwise.TrineSpatialFrameTrace
public import JainFirst.Native.StripAnalysis.FibreGaugeIndex
import all JainFirst.Pairwise.TrineSpatialResidualCoefficients
import all JainFirst.Floer.Strip
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Bounded inverse frame maps at an actual off-center trine-strip state. -/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.TrineAmbient

open Floer Floer.V4 NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000

local notation "P" => TrineProduct
local notation "Iₛ" => ModelWithCorners.prod (𝓡 2) (ModelWithCorners.prod (𝓡 2) (𝓡 2))
local notation "Fibre" => TrineArcFibre
local notation "Features" => TrineSpatialFeatures
local notation "Jets" => TrineSpatialJetFeatures
local notation "Point" => (ℝ × ℝ)
local notation "ι" => trineSpatialInclusion
local notation "μ" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {D : StripData trineProductForm} {input output : HamiltonianChord D globalTrine globalEquators}
  {u : Strip D input output} {δ : ℝ} (r : TrineSpatialOffCenterRegularity u δ)

local notation "ξ" => r.tube.fullBoundedValue r.coordinate
local notation "χ" => trineSpatialResidualFeatureMap r.reference.map r.transport
local notation "Plane" => trineSpatialPlanes r.reference.map r.transport (trineSpatialStripEdges r.reference)

/-- The retained actual coordinate has a bounded first derivative on the
whole closed strip, read from the true background of the current strip. -/
theorem TrineSpatialOffCenterRegularity.exists_coordinateFirstJet_bound
    (T' : StripProductTransport (trineSpatialIndexedMap u.map))
    (background' : Point →ᵇ Jets)
    (hJet' : ∀ z ∈ closedStrip, background' z = trineSpatialResidualJetAt u.map T' z) :
    ContDiffOn ℝ ∞ ξ closedStrip ∧
      ∃ C ≥ (0 : ℝ), ∀ z ∈ closedStrip, ‖fderivWithin ℝ ξ closedStrip z‖ ≤ C := by
  have hs := contDiffOn_trineSpatial_fullBoundedValue r.reference r.transport r.tube
    r.coordinate r.coordinate_core
  obtain ⟨M, hM, hB⟩ := exists_trineSpatial_centreAmbient_deriv_bound u T' background' hJet'
  have hCurrent : ∀ z ∈ closedStrip,
      ‖fderivWithin ℝ (ι ∘ stripMap (r.tube.map r.coordinate)) closedStrip z‖ ≤ M := by
    rw [r.actual_map]
    exact hB
  exact ⟨hs, exists_trineSpatial_fullBoundedValue_deriv_bound r.reference r.transport r.tube
    r.coordinate r.coordinate_core r.tube_literal r.background r.background_jet
    r.features r.background_mem r.domain M hM hCurrent⟩

variable (T' : StripProductTransport (trineSpatialIndexedMap u.map))
  (S' : SpatialStripTube Iₛ (M := P) δ (trineSpatialPlanes u.map T' (trineSpatialStripEdges u)))

local notation "Plane'" => trineSpatialPlanes u.map T' (trineSpatialStripEdges u)
local notation "ξ'" => S'.fullBoundedValue 0
local notation "χ'" => trineSpatialResidualFeatureMap u.map T'
local notation "F" => trineSpatialFrameChange r.reference u r.transport T' ξ ξ'
local notation "H" => trineSpatialFrameChange u r.reference T' r.transport ξ' ξ

/-- The actual two-way frame transition has bounded value and raw first-jet
symbols, with both coordinate pairs in their genuine coefficient domains. -/
theorem TrineSpatialOffCenterRegularity.frameChange_memLp
    (background' : Point →ᵇ Jets)
    (hJet' : ∀ z ∈ closedStrip, background' z = trineSpatialResidualJetAt u.map T' z) :
    (∀ z ∈ closedStrip, (χ z, ξ z) ∈ trineSpatialResidualDomain r.reference.map) ∧
    (∀ z ∈ closedStrip, (χ' z, ξ' z) ∈ trineSpatialResidualDomain u.map) ∧
    (ContDiffOn ℝ ∞ F closedStrip ∧ MemLp F ∞ μ ∧ MemLp (stripFibreJetField F) ∞ μ) ∧
    (ContDiffOn ℝ ∞ H closedStrip ∧ MemLp H ∞ μ ∧ MemLp (stripFibreJetField H) ∞ μ) := by
  obtain ⟨hξ, hξB⟩ := r.exists_coordinateFirstJet_bound T' background' hJet'
  obtain ⟨K, hK, hDom, hRange⟩ := exists_trineSpatial_fullBoundedValue_compactDomain
    r.reference r.transport r.tube r.coordinate (r.tube.core_subset_region r.coordinate_core)
    r.background r.background_jet r.features r.background_mem r.domain
  let K' : Set (Features × Fibre) := range (trineSpatialFeatures u.map T') ×ˢ {(0 : Fibre)}
  have hK' : IsCompact K' :=
    (isCompact_range (trineSpatialFeatures u.map T').continuous).prod isCompact_singleton
  obtain ⟨U', ρ, _, hρ, hU', hProduct⟩ := exists_trineSpatialResidualDomain u.map T'
  have hDom' : K' ⊆ trineSpatialResidualDomain u.map := by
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
    trineSpatialFrameChange_memLp r.reference u r.transport T' ξ ξ' hξ hξ'
      r.background background' r.background_jet hJet' hK hK' hDom' hRange hRange' hξB hξB',
    trineSpatialFrameChange_memLp u r.reference T' r.transport ξ' ξ hξ' hξ
      background' r.background hJet' r.background_jet hK' hK hDom hRange' hRange hξB' hξB⟩

/-- The retained native witness gives inverse bounded frame maps between
its original weighted source and the actual centered source, preserving
both moving boundary planes. -/
theorem TrineSpatialOffCenterRegularity.exists_frameMaps
    (hδ : 0 ≤ δ) (hTube' : S'.compactTube = trineSpatialCompactTube u.map T')
    (hMap' : S'.map 0 = u.map) (background' : Point →ᵇ Jets)
    (hJet' : ∀ z ∈ closedStrip, background' z = trineSpatialResidualJetAt u.map T' z) :
    ∃ forward : StripFibreMap Plane Plane', ∃ reverse : StripFibreMap Plane' Plane,
      forward.toFun = F ∧ reverse.toFun = H ∧
      (∀ z ∈ closedStrip, ∀ x, reverse.toFun z (forward.toFun z x) = x) ∧
      (∀ z ∈ closedStrip, ∀ x, forward.toFun z (reverse.toFun z x) = x) := by
  obtain ⟨hDom, hDom', ⟨hSmooth, hValue, hJet⟩, ⟨hSmooth', hValue', hJetInv⟩⟩ :=
    r.frameChange_memLp T' S' background' hJet'
  have hb := r.tube.core_subset_region r.coordinate_core
  have hc := S'.zero_mem_region
  have hMap : r.tube.map r.coordinate = S'.map 0 := r.actual_map.trans hMap'.symm
  let forward : StripFibreMap Plane Plane' :=
    { toFun := F
      smooth := hSmooth
      valueBound := hValue
      jetBound := hJet
      mapsPlanes := fun s ↦ ⟨fun x hx ↦ trineSpatialFrameChange_maps_planes
          r.reference r.transport u T' hδ r.tube S' r.tube_literal hTube'
          r.coordinate 0 hb hc hMap hDom' false s x hx,
        fun x hx ↦ trineSpatialFrameChange_maps_planes
          r.reference r.transport u T' hδ r.tube S' r.tube_literal hTube'
          r.coordinate 0 hb hc hMap hDom' true s x hx⟩ }
  let reverse : StripFibreMap Plane' Plane :=
    { toFun := H
      smooth := hSmooth'
      valueBound := hValue'
      jetBound := hJetInv
      mapsPlanes := fun s ↦ ⟨fun x hx ↦ trineSpatialFrameChange_maps_planes
          u T' r.reference r.transport hδ S' r.tube hTube' r.tube_literal
          0 r.coordinate hc hb hMap.symm hDom false s x hx,
        fun x hx ↦ trineSpatialFrameChange_maps_planes
          u T' r.reference r.transport hδ S' r.tube hTube' r.tube_literal
          0 r.coordinate hc hb hMap.symm hDom true s x hx⟩ }
  refine ⟨forward, reverse, rfl, rfl, ?_, ?_⟩
  · intro z hz x
    exact trineSpatialFrameChange_leftInverse r.reference u r.transport T'
      r.tube S' r.tube_literal hTube' r.coordinate 0 hb hc hMap hz (hDom z hz) (hDom' z hz) x
  · intro z hz x
    exact trineSpatialFrameChange_leftInverse u r.reference T' r.transport
      S' r.tube hTube' r.tube_literal 0 r.coordinate hc hb hMap.symm hz (hDom' z hz) (hDom z hz) x

end JainFirst.Pairwise.TrineAmbient
