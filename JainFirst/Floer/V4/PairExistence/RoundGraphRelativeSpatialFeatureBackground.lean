module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialFeatureTail
public import JainFirst.Floer.V4.PairExistence.RoundGraphRelativeTailC1
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.Floer.V4.PairExistence.ChordFlowUntwisting
import all JainFirst.Floer.V4.PairExistence.HeightGraphStripMap

/-!
# Actual bounded spatial backgrounds for the fixed-height perturbed pairs

The checked common chart decay applies to the exact strip with these data.
Its height-untwisted map is the map used by the certified physical frame.
-/

public noncomputable section

open Filter Function Manifold Matrix Set TauCeti
open scoped BoundedContinuousFunction ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "P" => (D → UnitSphere)
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "ChartModel" X => BoundaryCoordinates (Module.finrank ℝ (V5.braneModelSpace V E (V2.decoration X)))
local notation "L" X => V2.decoratedLabels G X
local notation "Point" => (ℝ × ℝ)
local notation "S" => Floer.closedStrip
local notation "Width" => Icc (0 : ℝ) 1

/-- The common decay interval furnishes the actual jet background for
every selected strip and every denominator-certified product frame. -/
theorem exists_roundGraphRelativePair_uniform_spatialJetBackground
    (pair : Option V2.Label → Option V2.Label → StripData (I := Iₛ) (sphereProductForm D))
    (hH : ∀ X Y : Option V2.Label,
      (pair X Y).hamiltonian = (roundGraphHeightPairData G φ X Y).hamiltonian)
    (hRound : RoundGraphChordGraphNeighborhoods G pair) :
    ∃ γ > (0 : ℝ), ∀ (X Y : Option V2.Label)
      (input output : HamiltonianChord (I := Iₛ) (pair X Y) (L X) (L Y))
      (u : Strip (pair X Y) input output),
      let u₀ := HeightGraphStripMap.ofStrip G X Y u
      let v := heightGraphStripStraightenedMap G X Y φ u₀
      ∀ (T : StripProductTransport v),
        (∀ d, SphereStripCertifiedTails (stripSphereCoordinate v d) (T.coords d).matrix) →
        ∀ (κ : ℝ), 0 < κ → κ < γ →
        ∀ (U : Set (RoundGraphSpatialFeature E)), range (roundGraphSpatialFeatures G φ u₀ T) ⊆ U →
        ∃ (b : Point →ᵇ RoundGraphSpatialJetFeatures E),
          b ∈ boundedCompositionDomain (U ×ˢ
            (univ : Set (RoundGraphSpatialFeature E × RoundGraphSpatialFeature E))) ∧
          closure (range b) ⊆ Prod.fst ⁻¹' range (roundGraphSpatialFeatures G φ u₀ T) ∧
          ∀ z ∈ S, b z = roundGraphSpatialJetAt G φ u₀ T z := by
  obtain ⟨γ, hγ, hC1⟩ := exists_roundGraphRelativePair_uniform_C1 G φ pair hH hRound
  refine ⟨γ, hγ, fun X Y input output u T hCert κ hκ hκγ U hU ↦ ?_⟩
  let u₀ := HeightGraphStripMap.ofStrip G X Y u
  let v := heightGraphStripStraightenedMap G X Y φ u₀
  have hv : v = chordFlowStraightenedMap (hσ).isNondegenerate u := by
    apply ContinuousMap.ext
    intro q
    change chordFlow (roundGraphHeightPairData G φ X Y) (q.2 : ℝ) 0 (u.map q) =
      chordFlow (pair X Y) (q.2 : ℝ) 0 (u.map q)
    unfold chordFlow chordVectorField
    rw [hH X Y]
  have hv' : v = (chordFlowStraightenedStrip hσ u).map := hv
  have hS : Set.prod (univ : Set ℝ) Width = S := by
    ext z
    exact ⟨fun hz ↦ hz.2, fun hz ↦ ⟨mem_univ _, hz⟩⟩
  let profile (ℓ : Filter ℝ) (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, ChartModel X) P (ChartModel X) ∞)
      (B : ℝ) (w : C(ChordInterval × ChordInterval, P)) (K : Set Point) : Prop :=
    ∀ᶠ s in ℓ, ∀ t ∈ Width, stripMap w (s, t) ∈ ψ.source ∧
      ‖ψ (stripMap w (s, t))‖ + ‖fderivWithin ℝ (ψ ∘ stripMap w) K (s, t)‖ ≤
        B * Real.exp (-κ * |s|)
  have hConvert (ℓ : Filter ℝ) (ψ : PartialDiffeomorph Iₛ 𝓘(ℝ, ChartModel X) P (ChartModel X) ∞)
      (B : ℝ) (hp : profile ℓ ψ B (chordFlowStraightenedStrip hσ u).map
        (Set.prod (univ : Set ℝ) Width)) : profile ℓ ψ B v S :=
    Eq.mp (congrArg₂ (profile ℓ ψ B) hv'.symm hS) hp
  apply exists_roundGraphSpatialJetBackground_of_chart_tails G φ u₀ T hU hCert hκ (W := ChartModel X)
  intro positive
  cases positive
  · obtain ⟨ψ, hs, hzero, hP⟩ := hC1 X Y output true
    obtain ⟨B, hB, hProf⟩ := hP input u κ hκ hκγ
    refine ⟨output.val chordStart, ψ, ?_, hs, hzero, B, hB, ?_⟩
    · intro t
      exact (congrArg (fun w : C(ChordInterval × ChordInterval, P) ↦ w (chordStart, t)) hv).trans
        (chordFlowStraightenedMap_atOutput (hσ).isNondegenerate u t)
    · exact hConvert atBot ψ B hProf
  · obtain ⟨ψ, hs, hzero, hP⟩ := hC1 X Y input false
    obtain ⟨B, hB, hProf⟩ := hP output u κ hκ hκγ
    refine ⟨input.val chordStart, ψ, ?_, hs, hzero, B, hB, ?_⟩
    · intro t
      exact (congrArg (fun w : C(ChordInterval × ChordInterval, P) ↦ w (chordFinish, t)) hv).trans
        (chordFlowStraightenedMap_atInput (hσ).isNondegenerate u t)
    · exact hConvert atTop ψ B hProf

end JainFirst.Floer.V4
