module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialZeroStrip
public import JainFirst.Floer.V4.PairExistence.SpatialStripRepresentationTopology
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap

/-!
# Actual regional nonstationary representation of completed graph-strip zeros

The exact finite-energy map is the one used by the spatial chart.
Its forward topology is the native compact-open topology before translation.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3800000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Point" => (ℝ × ℝ)

variable (pair : Option V2.Label → Option V2.Label → StripData (I := sphereProductModel (Dart E))
    (sphereProductForm (Dart E)))
  (hH : ∀ X Y : Option V2.Label, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
  (hRound : RoundGraphChordGraphNeighborhoods G pair)
  (X Y : Option V2.Label)
  (input output : HamiltonianChord (I := sphereProductModel (Dart E)) (pair X Y)
    (V2.decoratedLabels G X) (V2.decoratedLabels G Y))
  (u : Strip (pair X Y) input output)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)))

local notation "u₀" => HeightGraphStripMap.ofStrip G X Y u

variable (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate
  (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)) d) (T.coords d).matrix)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

include hH hRound hCert in
/-- The actual selected section zeros near a nonstationary reference strip
map continuously and injectively to native nonstationary strips. The
compactified map of each represented strip is the literal tube map. -/
theorem exists_roundGraphRelativeSpatialSectionZero_nonstationary_representation
    (hu : u.Nonstationary) {δ : ℝ} (hδ : 0 < δ)
    (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
      (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y u) T))
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u₀ T)
    (hmap : S.map 0 = u.map)
    (background : Point →ᵇ RoundGraphSpatialJetFeatures E)
    (hJet : ∀ w ∈ closedStrip, background w = roundGraphSpatialJetAt G φ u₀ T w)
    (U : Set (RoundGraphSpatialJetFeatures E)) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (roundGraphSpatialPrincipal G φ u₀ (pair X Y).complexStructure)
      (U ×ˢ Metric.ball (0 : D → EuclideanSpace ℝ (Fin 2)) S.radius))
    (hF : ContDiffOn ℝ ∞ (roundGraphSpatialZerothResidual G φ u₀ (pair X Y).complexStructure)
      (U ×ˢ Metric.ball (0 : D → EuclideanSpace ℝ (Fin 2)) S.radius))
    (hbackground : background ∈ boundedCompositionDomain U) :
    let W := StripW1p δ (roundGraphSpatialPlanes G φ u₀ T) 4
    let sectionMap := S.spatialSection background U hU
      (roundGraphSpatialPrincipal G φ u₀ (pair X Y).complexStructure)
      (roundGraphSpatialZerothResidual G φ u₀ (pair X Y).complexStructure) hG hF
    ∃ N : Set W, IsOpen N ∧ (0 : W) ∈ N ∧ N ⊆ S.region ∧
      ∃ r : {b : W // b ∈ N ∧ sectionMap b = 0} →
          {w : Floer.Strip (pair X Y) input output // w.Nonstationary},
        Continuous r ∧ Injective r ∧ (∀ b, (r b).val.map = S.map b.val) ∧
          ∃ b, b.val = 0 ∧ (r b).val = u := by
  let J := roundGraphSpatialPrincipal G φ u₀ (pair X Y).complexStructure
  let F := roundGraphSpatialZerothResidual G φ u₀ (pair X Y).complexStructure
  let sectionMap := S.spatialSection background U hU J F hG hF
  exact S.exists_continuous_injective_nonstationary_representation hδ.le u hu hmap sectionMap
    (S.spatialSection_zero background U hU J F hG hF)
    (fun b hb hz ↦ exists_roundGraphRelativeSpatialSectionZero_strip G φ pair hH hRound
      X Y input output u T hCert hδ S hTube hmap background hJet U hU hG hF
      hbackground b hb hz)

end JainFirst.Floer.V4
