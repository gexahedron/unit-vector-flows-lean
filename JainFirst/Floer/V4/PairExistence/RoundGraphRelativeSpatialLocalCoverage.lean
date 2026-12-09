module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialLocalCoverage

/-! One admissible weight interval for actual relative-strip local coverage. -/

public noncomputable section

open Function Manifold Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "L" X => V2.decoratedLabels G X

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The weight threshold is chosen before the relative pair family.
Every supplied actual tube with its retained jet background covers a
native compact-open neighborhood of its reference strip. -/
theorem exists_roundGraphRelativePair_uniform_spatialLocalCoverage :
    ∃ γ > (0 : ℝ), ∀
      (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) σ)
      (_ : ∀ X Y, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
      (_ : RoundGraphChordGraphNeighborhoods G pair)
      (X Y : Option V2.Label)
      {input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y)}
      (u : Strip (pair X Y) input output)
      (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ
        (HeightGraphStripMap.ofStrip G X Y u)))
      (δ : ℝ), 0 < δ → δ < γ →
      let v := HeightGraphStripMap.ofStrip G X Y u
      let planes := roundGraphSpatialPlanes G φ v T
      ∀ (S : SpatialStripTube Iₛ (M := P) δ planes)
        (_ : S.compactTube = roundGraphSpatialCompactTube G φ v T)
        (background : Point →ᵇ Jets)
        (_ : ∀ z ∈ closedStrip, background z = roundGraphSpatialJetAt G φ v T z),
        ∃ ε > (0 : ℝ), ∀ w : Strip (pair X Y) input output, dist w.map u.map < ε →
          ∃ b : StripW1p δ planes 4, b ∈ S.region ∧ S.map b = w.map := by
  obtain ⟨γ, hγ, hEnd⟩ := exists_roundGraphReferencePair_uniform_ambientChordJets G φ
  refine ⟨γ, hγ, ?_⟩
  intro pair hH hRound X Y input output u T δ hδ hδγ
  let rate := (δ + γ) / 2
  have hδrate : δ < rate := by dsimp [rate]; linarith
  have hrateγ : rate < γ := by dsimp [rate]; linarith
  dsimp only
  intro S hTube background hJet
  exact exists_roundGraphSpatialTube_native_map_ball G φ (pair X Y) u T hδrate
    S hTube background hJet
    (fun w ↦ hEnd pair hH hRound X Y input output w rate (hδ.trans hδrate) hrateγ)

end JainFirst.Floer.V4
