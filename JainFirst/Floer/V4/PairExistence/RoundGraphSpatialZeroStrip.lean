module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialZeroEquation
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialAmbientEnergy
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialMapGeometry
public import JainFirst.Floer.V4.PairExistence.SphereProductStripFiniteEnergy
public import JainFirst.Floer.V4.PairExistence.SpatialStripPhysicalEquation
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialNonlinearStructure
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialReferenceZero
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap

/-! Actual finite-energy native strips constructed from completed section zeros. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Analysis
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface NativeInterface.V2 JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}

variable (A : Floer.StripData (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere) (sphereProductForm (Dart E)))
  {input output : HamiltonianChord (I := sphereProductModel (Dart E))
    (M := Dart E → UnitSphere) A (V2.decoratedLabels G X) (V2.decoratedLabels G Y)}
  (v : Floer.Strip (I := sphereProductModel (Dart E)) (M := Dart E → UnitSphere) A
    (L₀ := V2.decoratedLabels G X) (L₁ := V2.decoratedLabels G Y) input output)

variable (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ
    (HeightGraphStripMap.ofStrip G X Y (P₀ := A) v)))
  {δ : ℝ} (S : SpatialStripTube (sphereProductModel (Dart E)) (M := Dart E → UnitSphere) δ
    (roundGraphSpatialPlanes G φ (HeightGraphStripMap.ofStrip G X Y (P₀ := A) v) T))

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "σ" => sphereProductForm D
local notation "u" => HeightGraphStripMap.ofStrip G X Y (P₀ := A) v

/-- The literal map of every completed zero is a native finite-energy strip.
The longitudinal feature hypothesis concerns only the reference geometry;
the displaced map's finite energy is proved from its own completed jet. -/
@[expose] def roundGraphSpatialSectionZeroStrip
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    (hmap : S.map 0 = v.map)
    (hHeight : chordVectorField A =
      fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)))
    (hδ : 0 < δ) (background : Point →ᵇ Jets)
    (hJet : ∀ w ∈ closedStrip, background w = roundGraphSpatialJetAt G φ u T w)
    (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (roundGraphSpatialPrincipal G φ u A.complexStructure)
      (U ×ˢ ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ (roundGraphSpatialZerothResidual G φ u A.complexStructure)
      (U ×ˢ ball (0 : Fibre) S.radius))
    (hbackground : background ∈ boundedCompositionDomain U)
    (b : StripW1p δ (roundGraphSpatialPlanes G φ u T) 4) (hb : b ∈ S.region)
    (hsection : S.spatialSection background U hU
      (roundGraphSpatialPrincipal G φ u A.complexStructure)
      (roundGraphSpatialZerothResidual G φ u A.complexStructure) hG hF b = 0)
    (hχs : MemLp (fun w ↦ fderivWithin ℝ (roundGraphSpatialFeatureMap G φ u T)
      closedStrip w (1, 0)) 2 (volume.restrict openStrip)) :
    Floer.Strip A input output := by
  have hSmooth := roundGraph_spatialSection_zero_smooth_closedStrip G φ A v T S hTube hmap
    hHeight hδ.le background hJet U hU hG hF hbackground b hb hsection
  have hEq := (roundGraph_spatialSection_zero_core_and_equation G φ A v T S hTube hmap
    hHeight hδ.le background hJet U hU hG hF hbackground b hb hsection).2
  have hds := memLp_roundGraphSpatialTube_ambient_longitudinal_two G φ u T S hTube
    hδ b hb hSmooth.1 hχs
  refine { map := S.map b
           atOutput := ?_
           atInput := ?_
           atLower := ?_
           atUpper := ?_
           smooth := hSmooth.2
           equation := hEq
           finiteEnergy := sphereProduct_stripFiniteEnergy_of_longitudinal_memLp D A
             (S.map b) hSmooth.2 hEq hds }
  · intro t
    rw [S.map_at_start, ← S.map_zero, hmap]
    exact v.atOutput t
  · intro t
    rw [S.map_at_finish, ← S.map_zero, hmap]
    exact v.atInput t
  · intro s
    exact roundGraphSpatialTube_map_compact_boundary G φ u T S hTube hδ.le hb false s
  · intro s
    exact roundGraphSpatialTube_map_compact_boundary G φ u T S hTube hδ.le hb true s

end JainFirst.Floer.V4
