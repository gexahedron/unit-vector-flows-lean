module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialSectionChart
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeSpatialFeatureBackground
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1

/-!
# Actual full-state spatial charts for the relative height graph pairs

The genuine chord decay constructs the bounded background of the finite
section. The particular denominator-certified global rotation frame is
retained for the native tail analysis.
-/

public noncomputable section

open Function Manifold Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "L" X => V2.decoratedLabels G X
local notation "Point" => (ℝ × ℝ)

/-- The original selected globally round height pairs are an actual
specialization of the relative chart theorem. -/
theorem roundGraphHeight_chordGraphNeighborhoods :
    RoundGraphChordGraphNeighborhoods G (roundGraphHeightPairData G φ) := by
  intro X Y g
  exact ⟨univ, isOpen_univ, fun _ _ ↦ mem_univ _, fun p _ ↦
    roundGraphHeightPairData_complexStructure G φ X Y p.1 p.2⟩

/-- Every actual strip for the selected relative height family has the
full literal spatial section acceptance at any positive weight. The
geometry and section use the same certified frame and actual background. -/
theorem exists_roundGraphRelativePair_spatialSectionCharts
    (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) σ)
    (hH : ∀ X Y : Option V2.Label,
      (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (hRound : RoundGraphChordGraphNeighborhoods G pair) :
    ∀ (X Y : Option V2.Label)
      (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
      (v : Strip (I := Iₛ) (M := P) (pair X Y) (L₀ := L X) (L₁ := L Y) input output) (δ : ℝ), 0 < δ →
      let u := HeightGraphStripMap.ofStrip G X Y v
      let w := heightGraphStripStraightenedMap G X Y φ u
      ∃ T : StripProductTransport w,
        (∀ d, SphereStripCertifiedTails (stripSphereCoordinate w d) (T.coords d).matrix) ∧
        ∃ b : Point →ᵇ RoundGraphSpatialJetFeatures E,
          (∀ z ∈ closedStrip, b z = roundGraphSpatialJetAt G φ u T z) ∧
          RoundGraphSpatialSectionOn G φ (pair X Y) v T δ b := by
  obtain ⟨γ, hγ, hBound⟩ := exists_roundGraphRelativePair_uniform_spatialJetBackground G φ pair hH hRound
  intro X Y input output v δ hδ
  let u := HeightGraphStripMap.ofStrip G X Y v
  obtain ⟨T, hT⟩ := exists_heightGraphStripProductTransport_certified G X Y φ u
  obtain ⟨b, _, hK, hJet⟩ := hBound X Y input output v T hT (γ / 2)
    (by linarith) (by linarith) univ (subset_univ _)
  have hHeight : chordVectorField (pair X Y) =
      fun _ ↦ (σ).hamiltonianVectorField (sphereProductHeight (roundGraphHeightAxes G φ X Y)) := by
    calc
      chordVectorField (pair X Y) = chordVectorField (roundGraphHeightPairData G φ X Y) := by
        unfold chordVectorField
        rw [hH X Y]
      _ = _ := roundGraphHeightPairData_vectorField G φ X Y
  exact ⟨T, hT, b, hJet,
    exists_roundGraph_spatialSectionChart_of_jetBackground G φ (pair X Y) v T hHeight δ hδ b hJet hK⟩

end JainFirst.Floer.V4
