module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialOpenImage
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialFredholm
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialLocalCoverage
public import JainFirst.NativeInterface.V2.StripSectionChartRestriction
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.Strip

/-! Open native strip charts from the actual relative graph data. -/

public noncomputable section

open Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 125000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "L" X => V2.decoratedLabels G X
local notation "B" X => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "pair₀" => roundGraphHeightPairData G φ

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Before selecting the relative pair family, choose a single positive
weight interval for the same realized Fredholm charts and literal open
native zero-set images. The source can be restricted inside any
prescribed open state neighbourhood of the centre. -/
theorem exists_roundGraphRelativePair_uniform_open_spatialSectionCharts :
    ∃ ε > (0 : ℝ), ∀
      (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) σ)
      (_ : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (pair₀ X Y).hamiltonian)
      (_ : RoundGraphChordGraphNeighborhoods G pair)
      (X Y : Option V2.Label)
      (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
      (u : Strip (pair X Y) input output) (_ : u.Nonstationary) (δ : ℝ), 0 < δ → δ < ε →
      let u₀ := HeightGraphStripMap.ofStrip G X Y u
      let w := heightGraphStripStraightenedMap G X Y φ u₀
      ∃ T : StripProductTransport w,
        (∀ d, SphereStripCertifiedTails (stripSphereCoordinate w d) (T.coords d).matrix) ∧
        ∃ b : Point →ᵇ Jets,
          (∀ z ∈ closedStrip, b z = roundGraphSpatialJetAt G φ u₀ T z) ∧
          let planes := roundGraphSpatialPlanes G φ u₀ T
          let A := pair X Y
          let g := roundGraphSpatialPrincipal G φ u₀ A.complexStructure
          let f := roundGraphSpatialZerothResidual G φ u₀ A.complexStructure
          ∃ (S : SpatialStripTube Iₛ (M := P) δ planes) (U : Set Jets) (hU : IsOpen U)
            (hG : ContDiffOn ℝ ∞ g (U ×ˢ ball (0 : Fibre) S.radius))
            (hF : ContDiffOn ℝ ∞ f (U ×ˢ ball (0 : Fibre) S.radius)),
            b ∈ boundedCompositionDomain U ∧
            S.compactTube = roundGraphSpatialCompactTube G φ u₀ T ∧ S.map 0 = u.map ∧
            (∀ (x : StripW1p δ planes 4) (t : ChordInterval),
              S.map x (chordStart, t) = u.map (chordStart, t) ∧
                S.map x (chordFinish, t) = u.map (chordFinish, t)) ∧
            let c := S.spatialSectionChart b U hU g f hG hF A input output
            c.SectionRealized A input output (B X) (B Y) ∧
            HasFDerivAt c.sectionMap (S.spatialLinearization b U hU g f hG hF) 0 ∧
            (S.spatialLinearization b U hU g f hG hF).IsFredholm ∧
            ∀ (N₀ : Set (StripW1p δ planes 4)), IsOpen N₀ → 0 ∈ N₀ →
              ∃ N : Set (StripW1p δ planes 4), IsOpen N ∧ 0 ∈ N ∧ N ⊆ N₀ ∩ S.region ∧
                (c.restrict N).SectionRealized A input output (B X) (B Y) ∧
                ∃ ρ > (0 : ℝ), ∃ r : {x : StripW1p δ planes 4 // x ∈ N ∧ c.sectionMap x = 0} →
                    {v : Strip A input output // v.Nonstationary},
                  IsOpenEmbedding r ∧ range r = {v | dist v.val.map u.map < ρ} ∧
                    (∀ x, (r x).val.map = S.map x.val) ∧
                    ∃ x, x.val = 0 ∧ (r x).val = u := by
  obtain ⟨εF, hεF, hFred⟩ := exists_roundGraphRelativePair_uniform_fredholm_spatialSectionCharts G φ
  obtain ⟨εC, hεC, hCovered⟩ := exists_roundGraphRelativePair_uniform_spatialLocalCoverage G φ
  refine ⟨min εF εC, lt_min hεF hεC, fun pair hH hRound X Y input output u hu δ hδ hδε ↦ ?_⟩
  obtain ⟨T, hCert, b, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, hEndMap, hRealized, hFD, hD⟩ :=
    hFred pair hH hRound X Y input output u δ hδ (hδε.trans_le (min_le_left _ _))
  refine ⟨T, hCert, b, hJet, S, U, hU, hG, hF, hBg, hTube, hMap, hEndMap, hRealized, hFD, hD, ?_⟩
  intro N₀ hN₀ hN₀₀
  have hCoverage := hCovered pair hH hRound X Y (input := input) (output := output) u T δ hδ
    (hδε.trans_le (min_le_right _ _)) S hTube b hJet
  obtain ⟨N, hN, hN₀', hSub, ρ, hρ, r, hEmb, hRange, hMap', hCentre⟩ :=
    exists_roundGraphRelativeSpatialSectionZero_nonstationary_openEmbedding_of_native_map_ball
      G φ pair hH hRound X Y input output u T hCert hu hδ S hTube hMap b hJet U hU hG hF hBg hD
      N₀ hN₀ hN₀₀ hCoverage
  refine ⟨N, hN, hN₀', hSub, ?_, ρ, hρ, r, hEmb, hRange, hMap', hCentre⟩
  exact hRealized.restrict hN (fun _ hx ↦ (hSub hx).2)

end JainFirst.Floer.V4
