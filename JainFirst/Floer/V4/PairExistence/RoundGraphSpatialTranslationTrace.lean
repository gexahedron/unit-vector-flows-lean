module

public import JainFirst.Floer.V4.PairExistence.RoundGraphSpatialTranslationField
public import JainFirst.Floer.V4.PairExistence.StripLongitudinalTangents
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Floer.Strip
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# Actual moving-plane traces of the spatial translation field

The two horizontal boundary curves stay on the actual embedded branes.
Their within-strip derivatives are therefore read by the same trace
planes as the full-state chart.
-/

public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

open Floer NativeInterface.V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3900000
set_option synthInstance.maxHeartbeats 120000

variable {V E : Type} [Fintype V] [Fintype E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) {X Y : Option V2.Label}
  (u : HeightGraphStripMap G X Y)
  (T : StripProductTransport (heightGraphStripStraightenedMap G X Y φ u))

local notation "D" => Dart E
local notation "P" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Jets" => RoundGraphSpatialJetFeatures E
local notation "Point" => (ℝ × ℝ)
local notation "phys" => stripMap u.map
local notation "planes" => roundGraphSpatialPlanes G φ u T
local notation "B" X => NativeInterface.V2.graphBranes G φ (V2.decoration X)
local notation "L" X => V2.decoratedLabels G X

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The smooth central translation field obeys the literal curved trace
conditions of the realized full-state chart. -/
theorem roundGraphSpatialTranslationField_mem_planes
    {δ : ℝ} (S : SpatialStripTube Iₛ (M := P) δ planes)
    (hTube : S.compactTube = roundGraphSpatialCompactTube G φ u T)
    (A : StripData (I := Iₛ) (sphereProductForm D))
    (i o : HamiltonianChord (I := Iₛ) A (L X) (L Y))
    (b : Point →ᵇ Jets) (U : Set Jets) (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ (roundGraphSpatialPrincipal G φ u A.complexStructure) (U ×ˢ ball (0 : Fibre) S.radius))
    (hF : ContDiffOn ℝ ∞ (roundGraphSpatialZerothResidual G φ u A.complexStructure) (U ×ˢ ball (0 : Fibre) S.radius))
    (hChart : (S.spatialSectionChart b U hU (roundGraphSpatialPrincipal G φ u A.complexStructure)
      (roundGraphSpatialZerothResidual G φ u A.complexStructure) hG hF A i o).SectionRealized A i o (B X) (B Y)) :
    ∀ s : ℝ, roundGraphSpatialTranslationField G φ u T (s, 0) ∈ planes false s ∧
      roundGraphSpatialTranslationField G φ u T (s, 1) ∈ planes true s := by
  obtain ⟨hL₀, hL₁, _, _, _, _, _, _, _, _, hLower, hUpper, _, _, _⟩ := hChart
  have hMap : S.map 0 = u.map := by
    apply ContinuousMap.ext
    intro q
    exact (S.map_zero q).trans ((congrArg (fun f ↦ f (q, 0)) hTube).trans
      (roundGraphSpatialCompactTube_zero G φ u T q))
  have hp₀ : chordParameter 0 = chordStart := projIcc_of_mem _ chordStart.property
  have hp₁ : chordParameter 1 = chordFinish := projIcc_of_mem _ chordFinish.property
  have hIn₀ (r : ℝ) : phys (r, 0) ∈ (B X).support := by
    rw [hL₀]
    change u.map (stripParameter r, chordParameter 0) ∈ L X
    rw [hp₀]
    exact u.atLower (stripParameter r)
  have hIn₁ (r : ℝ) : phys (r, 1) ∈ (B Y).support := by
    rw [hL₁]
    change u.map (stripParameter r, chordParameter 1) ∈ L Y
    rw [hp₁]
    exact u.atUpper (stripParameter r)
  intro s
  let vel := fun z : Point ↦ (mfderivWithin 𝓘(ℝ, Point) Iₛ phys closedStrip z (1, 0) : Fibre)
  have hT₀ : (B X).TangentAt (stripMap (S.map 0) (s, 0)) (vel (s, 0)) := by
    rw [hMap]
    exact (B X).tangentAt_of_strip_longitudinal
      ((graphBranes_valid G φ (V2.decoration X)).2.1.isSmoothEmbedding)
      u.smooth ⟨le_rfl, zero_le_one⟩ hIn₀ s
  have hT₁ : (B Y).TangentAt (stripMap (S.map 0) (s, 1)) (vel (s, 1)) := by
    rw [hMap]
    exact (B Y).tangentAt_of_strip_longitudinal
      ((graphBranes_valid G φ (V2.decoration Y)).2.1.isSmoothEmbedding)
      u.smooth ⟨zero_le_one, le_rfl⟩ hIn₁ s
  constructor
  · rw [roundGraphSpatialTranslationField_eq_mfderivWithin G φ u T S hTube
      (show (s, (0 : ℝ)) ∈ closedStrip from ⟨le_rfl, zero_le_one⟩)]
    exact (hLower 0 S.zero_mem_core s (vel (s, 0))).2 hT₀
  · rw [roundGraphSpatialTranslationField_eq_mfderivWithin G φ u T S hTube
      (show (s, (1 : ℝ)) ∈ closedStrip from ⟨zero_le_one, le_rfl⟩)]
    exact (hUpper 0 S.zero_mem_core s (vel (s, 1))).2 hT₁

end JainFirst.Floer.V4

