module

public import JainFirst.Pairwise.MixedStageEndWeights
public import JainFirst.Floer.V4.PairExistence.RoundReference
public import JainFirst.Floer.V4.PairExistence.HeightFlowRotations
public import JainFirst.Floer.V4.PairExistence.ChordFlowBoundary
public import JainFirst.Native.BlockF2CompatibleStripInverse
import all JainFirst.Floer.V4.Cards.GeneratorsFlow
import all JainFirst.NativeInterface.V2.Application

import all JainFirst.Floer.V4.PairExistence.RoundReference
import all JainFirst.Floer.V4.PairExistence.HeightPairFlow
import all TauCeti.Geometry.Symplectic.Manifold.AlmostComplex.Family
import all JainFirst.Pairwise.StageBraneGeometry

/-!
# The actual round height datum and endpoint preimages for proper stages

The vertex and stage parameters are read at the literal Hamiltonian chord
ends, and moving-frame straightening preserves the fixed round structure.
-/

public noncomputable section

open Function Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise

open Floer Floer.V4 NativeInterface.V2 Native.Slice.Block

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option synthInstance.maxHeartbeats 200000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Iₛ" => sphereProductModel D
local notation "σ" => sphereProductForm D
local notation "hσ" => sphereProductForm_isSymplectic D
local notation "Mₛ" => (D → UnitSphere)
local notation "Iᵥ" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "Eₛ" => (D → EuclideanSpace ℝ (Fin 2))
local notation "B" => graphBranes G φ Floer.V2.Label.vertex
local notation "J₀" => potentialProductStructure D
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The selected height Hamiltonian with the actual fixed round product structure. -/
abbrev mixedStageRoundData (a : D → Vec3) : StripData σ :=
  sphereHeightStripData (roundReferenceStripData D) a

omit [DecidableEq E] in
/-- The actual moving-frame end structure is constant in time, not an
independently prescribed operator. -/
theorem mixedStageRoundData_pulledStructure (a : D → Vec3)
    (t : ℝ) (x : Mₛ) (v : TangentSpace Iₛ x) :
    chordFlowPulledStructure (mixedStageRoundData a) (hσ).isNondegenerate x t v =
      (J₀).toEndomorphism x v :=
  chordFlowPulledStructure_eq_round_of_height (mixedStageRoundData a) a
    (by rfl) (by
      intro τ y
      rw [mixedStageRoundData, sphereHeightStripData_complexStructure]
      rfl) t x v

/-- The literal brane preimages of an actual stage chord's two endpoints. -/
structure MixedStageChordCorner (P : StripData (I := Iₛ) σ) (s : Finset E)
    (g : mixedStageChord G P s) where
  lower : V → TrineLevel
  upper : NativeStageCarrier s
  atLower : vertexBraneParam G φ lower = g.val chordStart
  atUpper : nativeStageParam s upper = g.val chordFinish

theorem nonempty_mixedStageChordCorner {P : StripData (I := Iₛ) σ} {s : Finset E}
    (g : mixedStageChord G P s) : Nonempty (MixedStageChordCorner G φ P s g) := by
  obtain ⟨p, hp⟩ : g.val chordStart ∈ (B).support :=
    (graphBranes_support G φ Floer.V2.Label.vertex).symm ▸ g.property.1
  obtain ⟨q, hq⟩ : g.val chordFinish ∈ (nativeStageBrane s).support :=
    (nativeStageBrane_support s).symm ▸ g.property.2.1
  exact ⟨⟨p, q, hp, hq⟩⟩


end JainFirst.Pairwise
