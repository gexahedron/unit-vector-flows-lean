module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityOrdinary
public import JainFirst.Pairwise.NativeSelectedContinuationRegularityReadoutBranes
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactCases
public import JainFirst.Pairwise.NativeSelectedContinuationRegularitySelection
public import JainFirst.Pairwise.NativeSelectedContinuationSectionCompactCases
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.NativeInterface.V2.Strips

/-!
# Same-witness readout family adapter

UNCOMPILED SOURCE CANDIDATE. Outside production and active contribution manifests.
Derived from the original API at 12c328d9fde7d002071c04dbacc8672493899ad8.
Every geometry property belongs to the same existential regularity chart and state.
No family, endpoint, weight, selected member, or parameter is replaced.
No parameter-selection call is introduced.

 Global regular selection for the complete original ordinary-stage families,
including the empty stage. The retained original weight supplies actual end
spectra and all-parameter jets. Original chord finiteness makes a single
parameter regular for every full endpoint pair, with no energy cutoff. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
open Unconditional.ContinuationData Unconditional.ContinuationEndJets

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
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

local instance NativeSelectedContinuationRegularityReadoutOrdinaryFeatureFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  infer_instance
local notation "Λ" => HilbertParameters
local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex
local notation "VertexModel" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

set_option synthInstance.maxHeartbeats 160000 in
local instance ordinaryRegularFeatureJetProperWithReadout : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : Λ} {δ : ℝ}

/-- The good parameters are residual for all actual native solutions with
these original full chords. The original all-stage weight supplies every
spectral and end-jet input, including at the empty stage. -/
theorem residual_retainedOrdinaryFixedPair_regular_withReadoutGeometry
    (hWeight : ∀ P : OrdinaryStageFamily G φ axes F aL,
      OrdinaryStageAllStagesAdmissible G φ P δ)
    (P₁ P₂ : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (K : CompactContinuationFamily (P₁.data s) (P₂.data s))
    (input : mixedStageChord G (P₂.data s) s) (output : mixedStageChord G (P₁.data s) s) :
    ∀ᶠ b in residual Λ,
      ∀ u : ContinuationStrip (K.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ edgeStage s) input.val output.val,
        NativeRegularAtWithChart (Z := Jet) K.family δ (fun _ ↦ G.vertexConstraint)
          (fun _ ↦ edgeStage s) (fun _ ↦ Vertex) (fun _ ↦ nativeStageBrane s)
          input.val output.val
            (fun C ↦ Nonempty (ChartReadoutGeometry incl C)) (b,u.map) := by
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
  apply residual_braneCompactContinuation_regular_withReadoutGeometry Vertex (nativeStageBrane s)
    (Floer.V4.graphBranes_valid G φ _).2.1 (nativeStageBrane_valid s).2.1 K.family
    (graphBranes_support G φ Floer.V2.Label.vertex) (nativeStageBrane_support s)
    input output hWeightPlus hWeightMinus hSPlus hSMinus
  intro b u
  exact ordinaryContinuationEndJets G φ hWeight P₁ P₂ s s K b _ _
    (fun _ _ ↦ ⟨rfl,rfl⟩) (fun _ _ ↦ ⟨rfl,rfl⟩) u

/-- All full original endpoint pairs at one ordinary stage, for the same
continuation family and parameter. This includes every solution and index. -/
def OrdinaryFamilyRegularWithReadout
    (P₁ P₂ : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (K : CompactContinuationFamily (P₁.data s) (P₂.data s)) (δ : ℝ) (b : Λ) : Prop :=
  ∀ (input : mixedStageChord G (P₂.data s) s) (output : mixedStageChord G (P₁.data s) s),
    ∀ u : ContinuationStrip (K.family.data b) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ edgeStage s) input.val output.val,
      NativeRegularAtWithChart (Z := Jet) K.family δ (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ edgeStage s) (fun _ ↦ Vertex) (fun _ ↦ nativeStageBrane s)
        input.val output.val
          (fun C ↦ Nonempty (ChartReadoutGeometry incl C)) (b,u.map)


/-- Forget only the geometry property at the same chart, state and parameter. -/
theorem OrdinaryFamilyRegularWithReadout.toOrdinaryFamilyRegular
    {P₁ P₂ : OrdinaryStageFamily G φ axes F aL} {s : Finset E}
    {K : CompactContinuationFamily (P₁.data s) (P₂.data s)} {b : Λ}
    (h : OrdinaryFamilyRegularWithReadout G φ P₁ P₂ s K δ b) :
    OrdinaryFamilyRegular G φ P₁ P₂ s K δ b := by
  intro input output u
  exact (h input output u).toNativeRegularAt

/-- Finiteness of the actual original chord carriers discharges the
simultaneous endpoint selection, including the empty and chordless stages. -/
theorem residual_OrdinaryFamilyRegularWithReadout
    (hWeight : ∀ P : OrdinaryStageFamily G φ axes F aL,
      OrdinaryStageAllStagesAdmissible G φ P δ)
    (P₁ P₂ : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (K : CompactContinuationFamily (P₁.data s) (P₂.data s)) :
    ∀ᶠ b in residual Λ, OrdinaryFamilyRegularWithReadout G φ P₁ P₂ s K δ b := by
  let _ : Finite (mixedStageChord G (P₂.data s) s) := chordFiniteness G φ _ F aL P₂ s
  let _ : Finite (mixedStageChord G (P₁.data s) s) := chordFiniteness G φ _ F aL P₁ s
  apply eventually_countable_forall.2
  intro input
  apply eventually_countable_forall.2
  intro output
  exact residual_retainedOrdinaryFixedPair_regular_withReadoutGeometry G φ hWeight P₁ P₂ s K input output

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
