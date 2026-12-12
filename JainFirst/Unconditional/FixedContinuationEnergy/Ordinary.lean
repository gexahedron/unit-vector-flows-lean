module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityOrdinary

public import JainFirst.Unconditional.ContinuationActualIndex.CompactBranes
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactCases
public import JainFirst.Pairwise.NativeSelectedContinuationRegularitySelection
public import JainFirst.Pairwise.NativeSelectedContinuationSectionCompactCases
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.NativeInterface.V2.Strips

public import JainFirst.Unconditional.FixedContinuationEnergy.CompactBound
public import JainFirst.Unconditional.FixedContinuationEnergy.Outgoing
public import JainFirst.Unconditional.FixedContinuationEnergy.Vertex
public import JainFirst.Unconditional.ContinuationActualIndex.CompactIndexOrdinary
public import JainFirst.Pairwise.NativeStageClosedArea

/-! The bound at each ordinary stage with its original all-stage weight. -/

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
local instance energyOrdinaryJetProper : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] A) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : Λ} {δ : ℝ}

open JainFirst.Unconditional.FixedContinuationEnergy

local instance : SimplyConnectedSpace (Dart E → UnitSphere) :=
  GraphCoefficients.NativeStageArea.compactStageAmbient_simplyConnected (E := E)

def OrdinaryFamilyBounded
    (P₁ P₂ : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (K : CompactContinuationFamily (P₁.data s) (P₂.data s)) (δ : ℝ) (b : Λ) : Prop :=
  ∀ (input : mixedStageChord G (P₂.data s) s) (output : mixedStageChord G (P₁.data s) s),
    CompactBound (Z := Jet) Vertex (nativeStageBrane s) K.family δ b input output

theorem ordinary_bounded
    (hWeight : ∀ P : OrdinaryStageFamily G φ axes F aL,
      OrdinaryStageAllStagesAdmissible G φ P δ)
    (P₁ P₂ : OrdinaryStageFamily G φ axes F aL) (s : Finset E)
    (K : CompactContinuationFamily (P₁.data s) (P₂.data s)) (b : Λ)
    (hi : OrdinaryFamilyIndexed G φ P₁ P₂ s K δ b) :
    OrdinaryFamilyBounded G φ P₁ P₂ s K δ b := by
  intro input output
  refine compact_bound Vertex (nativeStageBrane s) K.family δ b input output
    (graphBranes_support G φ Floer.V2.Label.vertex) (nativeStageBrane_support s)
    (Floer.V4.graphBranes_valid G φ _) (nativeStageBrane_valid s)
    (vertex_calibrated G φ) (stage_calibrated G φ s) (hi input output) ?_
  intro u
  exact ordinaryContinuationEndJets G φ hWeight P₁ P₂ s s K b _ _
    (fun _ _ ↦ ⟨rfl,rfl⟩) (fun _ _ ↦ ⟨rfl,rfl⟩) u

end JainFirst.Pairwise.NativeSelectedContinuationRegularity
