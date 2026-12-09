module

public import JainFirst.Floer.V4.PairExistence.RoundGraphAmbientTailJets
public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTranslationOrbit
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap
import all JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.NativeInterface.V2.Strips
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Uniform native translation at the actual graph chart centre

The common weight interval is chosen before the relative pair family.
A chart from the realized spatial construction has its original central
translation in the kernel with a normalized bounded slice functional.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2 JainFirst.Analysis JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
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
local notation "ν" => (volume.restrict openStrip : Measure Point)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- At every positive weight below one common threshold, the actual
central orbit belongs to the literal completed carrier of each given
realized chart, is nonzero and normalized by a bounded functional, and
is annihilated by the chart's actual derivative. -/
theorem exists_roundGraphRelativePair_uniform_spatialTranslationOrbit :
    ∃ γ > (0 : ℝ), ∀
      (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) σ)
      (_ : ∀ X Y, (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
      (_ : RoundGraphChordGraphNeighborhoods G pair)
      (X Y : Option V2.Label)
      {input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y)}
      (u : Strip (pair X Y) input output) (_ : u.Nonstationary)
      (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ
        (HeightGraphStripMap.ofStrip G X Y u)))
      (δ : ℝ), 0 < δ → δ < γ →
      let A := pair X Y
      let v := HeightGraphStripMap.ofStrip G X Y u
      let planes := roundGraphSpatialPlanes G φ v T
      let g := roundGraphSpatialPrincipal G φ v A.complexStructure
      let f := roundGraphSpatialZerothResidual G φ v A.complexStructure
      ∀ (S : SpatialStripTube Iₛ (M := P) δ planes)
        (_ : S.compactTube = roundGraphSpatialCompactTube G φ v T)
        (b : Point →ᵇ Jets) (U : Set Jets) (hU : IsOpen U) (_ : b ∈ boundedCompositionDomain U)
        (_ : ∀ w ∈ closedStrip, b w = roundGraphSpatialJetAt G φ v T w)
        (hG : ContDiffOn ℝ ∞ g (U ×ˢ ball (0 : Fibre) S.radius))
        (hF : ContDiffOn ℝ ∞ f (U ×ˢ ball (0 : Fibre) S.radius))
        (_ : (S.spatialSectionChart b U hU g f hG hF A input output).SectionRealized A input output (B X) (B Y)),
        ∃ (orbit : StripW1p δ planes 4) (slice : StripW1p δ planes 4 →L[ℝ] ℝ),
          (orbit.val : Point → Fibre × Fibre × Fibre) =ᵐ[ν]
            stripJet δ (fun z ↦ (S.frame 0 z : Fibre ≃L[ℝ] Fibre)
              (mfderiv 𝓘(ℝ, Point) Iₛ (stripMap u.map) z (1, 0))) ∧
          orbit ≠ 0 ∧ slice orbit = 1 ∧ S.spatialLinearization b U hU g f hG hF orbit = 0 := by
  obtain ⟨γ, hγ, hJ⟩ := exists_roundGraphReferencePair_uniform_ambientChordJets G φ
  refine ⟨γ, hγ, ?_⟩
  intro pair hH hRound X Y input output u hu T δ hδ hδγ
  let rate := (δ + γ) / 2
  have hδrate : δ < rate := by
    dsimp [rate]
    linarith
  have hrateγ : rate < γ := by
    dsimp [rate]
    linarith
  dsimp only
  intro S hTube b U hU hBg hJet hG hF hChart
  exact exists_roundGraphSpatialTranslationOrbit_of_ambientChordJets G φ (pair X Y) (hH X Y) u hu T
    hδrate (hJ pair hH hRound X Y input output u rate (hδ.trans hδrate) hrateγ)
    S hTube b U hU hBg hJet hG hF hChart

end JainFirst.Floer.V4

