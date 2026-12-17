module

public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialFeatureL2
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialZeroStrip
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialZeroCriterion
import all JainFirst.Floer.V4.PairExistence.SpatialStripRepresentationTopology
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.Strip
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap

/-! Exact native-strip characterization of the actual relative section zero set. -/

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
local notation "Iₛ" => sphereProductModel D
local notation "P" => (D → UnitSphere)
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "ChartModel" X => BoundaryCoordinates (Module.finrank ℝ (V5.braneModelSpace V E (V2.decoration X)))
local notation "L" X => V2.decoratedLabels G X
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1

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
local notation "v" => heightGraphStripStraightenedMap G X Y φ u₀
local notation "feature" => roundGraphSpatialFeatureMap G φ u₀ T

variable (hCert : ∀ d, SphereStripCertifiedTails (stripSphereCoordinate
  (heightGraphStripStraightenedMap G X Y φ (HeightGraphStripMap.ofStrip G X Y u)) d) (T.coords d).matrix)


local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

include hH hRound hCert in
/-- A regional state solves the actual completed equation exactly when
its tube map is the map of a unique native finite-energy strip. -/
theorem roundGraphRelative_spatialSection_zero_iff_native_strip
    {δ : ℝ} (hδ : 0 < δ)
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
    (hbackground : background ∈ boundedCompositionDomain U)
    (b : StripW1p δ (roundGraphSpatialPlanes G φ u₀ T) 4) (hb : b ∈ S.region)
    : S.spatialSection background U hU
      (roundGraphSpatialPrincipal G φ u₀ (pair X Y).complexStructure)
      (roundGraphSpatialZerothResidual G φ u₀ (pair X Y).complexStructure) hG hF b = 0 ↔
      ∃! w : Floer.Strip (pair X Y) input output, w.map = S.map b := by
  have hHeight : chordVectorField (pair X Y) =
      fun _ ↦ (sphereProductForm D).hamiltonianVectorField
        (sphereProductHeight (roundGraphHeightAxes G φ X Y)) := by
    calc
      chordVectorField (pair X Y) = chordVectorField (roundGraphHeightPairData G φ X Y) := by
        unfold chordVectorField
        rw [hH X Y]
      _ = _ := roundGraphHeightPairData_vectorField G φ X Y
  constructor
  · intro hsection
    obtain ⟨w, hw⟩ := exists_roundGraphRelativeSpatialSectionZero_strip G φ pair hH hRound
      X Y input output u T hCert hδ S hTube hmap background hJet U hU hG hF hbackground b hb hsection
    refine ⟨w, hw, ?_⟩
    intro w' hw'
    exact NativeInterface.V2.SpatialStripTube.nativeStrip_map_injective (hw'.trans hw.symm)
  · rintro ⟨w, hw, _⟩
    exact (roundGraph_spatialSection_zero_of_native_map G φ (pair X Y) u T S hTube hmap
      hHeight hδ.le background hJet U hU hG hF hbackground b hb w hw).2

end JainFirst.Floer.V4
