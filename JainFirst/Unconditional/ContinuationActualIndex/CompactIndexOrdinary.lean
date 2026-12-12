module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityOrdinary

public import JainFirst.Unconditional.ContinuationActualIndex.CompactBranes
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactCases
public import JainFirst.Pairwise.NativeSelectedContinuationRegularitySelection
public import JainFirst.Pairwise.NativeSelectedContinuationSectionCompactCases
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.NativeInterface.V2.Strips

/-! Keep the compact index on each original physical state in the Ordinary cases.
The full-chord and end-jet argument follows NativeSelectedContinuationRegularityOrdinary. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open Unconditional.ContinuationData Unconditional.ContinuationEndJets

open JainFirst.Unconditional.ContinuationActualIndex.CompactEndGauge

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9000000

open Unconditional.ContinuationWeight Unconditional.OrdinaryStage GraphTrace

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "I" => sphereProductModel D
local notation "Target" => D → UnitSphere
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "A" => D → Vec3
local notation "Point" => ℝ × ℝ
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures Fibre A
local notation "Jet" => Feature × (Point →L[ℝ] Feature)
local notation "Λ" => HilbertParameters
local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex
local notation "VertexModel" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

set_option synthInstance.maxHeartbeats 160000 in
local instance indexedOrdinaryRegularFeatureJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : Λ} {δ : ℝ}

/-- The good parameters are residual for all actual native solutions with
these original full chords. The original all-stage weight supplies every
spectral and end-jet input, including at the empty stage. -/
theorem residual_retainedOrdinaryFixedPair_indexed
    (hWeight : ∀ P : OrdinaryStageFamily G φ axes F aL,
      OrdinaryStageAllStagesAdmissible G φ P δ)
    (P₁ P₂ : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (K : CompactContinuationFamily (P₁.data s) (P₂.data s))
    (input : mixedStageChord G (P₂.data s) s) (output : mixedStageChord G (P₁.data s) s) :
    ∀ᶠ b in residual Λ,
      ∀ u : ContinuationStrip (K.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ edgeStage s) input.val output.val,
        IndexedAt (Z := Jet) K.family δ (fun _ ↦ G.vertexConstraint)
          (fun _ ↦ edgeStage s) (fun _ ↦ Vertex) (fun _ ↦ nativeStageBrane s)
          input.val output.val (b,u.map) := by
  obtain ⟨gPlus,hWeightPlus,hSPlus⟩ :=
    NativeSelectedContinuationFredholm.ordinaryCompactSpectra_at_retainedWeight G φ P₂ (hWeight P₂) s
      (NativeSelectedContinuationFredholm.ordinaryStage_is_base_or_height_of_chord G φ P₂ s input) input
  obtain ⟨gMinus,hWeightMinus,hSMinus⟩ :=
    NativeSelectedContinuationFredholm.ordinaryCompactSpectra_at_retainedWeight G φ P₁ (hWeight P₁) s
      (NativeSelectedContinuationFredholm.ordinaryStage_is_base_or_height_of_chord G φ P₁ s output) output
  let _ : (Vertex).model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : IsManifold (Vertex).model ∞ (Vertex).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (nativeStageBrane s).model.Boundaryless := inferInstanceAs (nativeStageModel s).Boundaryless
  let _ : IsManifold (nativeStageBrane s).model ∞ (nativeStageBrane s).carrier := (nativeStageBrane_valid s).1
  apply residual_braneCompactContinuation_indexed Vertex (nativeStageBrane s)
    (Floer.V4.graphBranes_valid G φ _) (nativeStageBrane_valid s) K.family
    (graphBranes_support G φ Floer.V2.Label.vertex) (nativeStageBrane_support s)
    input output hWeightPlus hWeightMinus hSPlus hSMinus
  intro b u
  exact ordinaryContinuationEndJets G φ hWeight P₁ P₂ s s K b _ _
    (fun _ _ ↦ ⟨rfl,rfl⟩) (fun _ _ ↦ ⟨rfl,rfl⟩) u

/-- All full original endpoint pairs at one ordinary stage, for the same
continuation family and parameter. This includes every solution and index. -/
def OrdinaryFamilyIndexed
    (P₁ P₂ : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (K : CompactContinuationFamily (P₁.data s) (P₂.data s)) (δ : ℝ) (b : Λ) : Prop :=
  ∀ (input : mixedStageChord G (P₂.data s) s) (output : mixedStageChord G (P₁.data s) s),
    ∀ u : ContinuationStrip (K.family.data b) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ edgeStage s) input.val output.val,
      IndexedAt (Z := Jet) K.family δ (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ edgeStage s) (fun _ ↦ Vertex) (fun _ ↦ nativeStageBrane s)
        input.val output.val (b,u.map)

/-- Finiteness of the actual original chord carriers discharges the
simultaneous endpoint selection, including the empty and chordless stages. -/
theorem residual_retainedOrdinaryFamily_indexed
    (hWeight : ∀ P : OrdinaryStageFamily G φ axes F aL,
      OrdinaryStageAllStagesAdmissible G φ P δ)
    (P₁ P₂ : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (K : CompactContinuationFamily (P₁.data s) (P₂.data s)) :
    ∀ᶠ b in residual Λ, OrdinaryFamilyIndexed G φ P₁ P₂ s K δ b := by
  let _ : Finite (mixedStageChord G (P₂.data s) s) := chordFiniteness G φ _ F aL P₂ s
  let _ : Finite (mixedStageChord G (P₁.data s) s) := chordFiniteness G φ _ F aL P₁ s
  apply eventually_countable_forall.2
  intro input
  apply eventually_countable_forall.2
  intro output
  exact residual_retainedOrdinaryFixedPair_indexed G φ hWeight P₁ P₂ s K input output

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
