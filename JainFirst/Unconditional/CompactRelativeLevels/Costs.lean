module

public import JainFirst.Unconditional.CompactRelativeLevels.Tail
public import JainFirst.Unconditional.CompactHomotopySmallEnergy.Paper
public import JainFirst.Unconditional.CompactCompositionInverse.Endpoints
public import JainFirst.Unconditional.FixedContinuationEnergy.Selected
public import JainFirst.Validation.OriginalCompactPaperRegularParameter
import all JainFirst.Floer.ContinuationCore
import all JainFirst.GraphNativeStripConcentration
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Pairwise.MixedStageEndWeights
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral

/-! The actual outgoing Hamiltonian image uses its own full chords. Both
incoming supports are identified by their given embeddings. -/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactRelativeLevels

open ContinuationCentralEquationPassage CompactHomotopySmallEnergy

open JainFirst.Unconditional.FixedContinuationEnergy
  JainFirst.Unconditional.RelativeParameterRegularity
  JainFirst.Unconditional.CompactCompositionInverse
  JainFirst.Unconditional.CompactCompositionFrames

open JainFirst.Unconditional.RelativeContinuationFredholm
  JainFirst.Unconditional.RelativeHomotopyChartCover

open JainFirst.Pairwise
open Pairwise.NativeRelativeContinuationMoving
open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2
  Pairwise.NativeRelativeContinuation Pairwise.NativeRelativeContinuationSection
  Unconditional.ContinuationData Unconditional.ContinuationEndJets
  Unconditional.RelativeIdentityRegularity JainFirst.Native.StripAnalysis
  Unconditional.ContinuationNearbyCoordinates Pairwise.NativeSelectedContinuationSection
  Pairwise.NativeSelectedContinuationFredholm

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 240000
set_option maxHeartbeats 14000000

open Pairwise.NativeBaseStage Unconditional.SelectedWeight Unconditional.StageRegularity
  Unconditional.CylindricalEndData.Selection

open _root_.JainFirst.Pairwise Pairwise.GraphTrace Pairwise.CylindricalGraphBraneAttachment
  Pairwise.NativeCylindricalGraph Pairwise.NativeCylindricalOriginalEnds
  Pairwise.NativeCylindricalReindex Pairwise.NativeCylindricalMemberCapAssembly
  Unconditional.ContinuationWeight Unconditional.OrdinaryStage
  Unconditional.CylindricalEndData Unconditional.CylindricalEndData.Boundary

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex
local notation "VertexModel" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))

local notation "Λ" => HilbertParameters
local notation "Triple" => Λ × Λ × Λ


theorem cost_image
    (edge : E) {R : ℝ} (hR : 0 < R) [Fact (R < 1 / 8)]
    {axes : D → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P₀ : OrdinaryStageFamily G φ axes F aL)
    {δ : ℝ} (hOrd : OrdinaryStageAllStagesAdmissible G φ P₀ δ) (s : Finset E) :
    EndCost (imageDatum G φ edge hR P₀ s) G.vertexConstraint
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (insert edge s,true)).support := by
  let Y := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (insert edge s,true)
  let _ : (Vertex).model.Boundaryless := graphBrane_model_boundaryless G φ Floer.V2.Label.vertex
  let _ : CompactSpace (Vertex).carrier := compact_graphBrane_carrier G φ Floer.V2.Label.vertex
  let _ : IsManifold (Vertex).model ∞ (Vertex).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : Y.model.Boundaryless := inferInstanceAs (nativeStageModel (insert edge s)).Boundaryless
  let _ : CompactSpace Y.carrier := inferInstanceAs (CompactSpace (NativeStageCarrier (insert edge s)))
  let _ : IsManifold Y.model ∞ Y.carrier :=
    (nativeTraceEndStageBrane_valid hR (Fact.out (p := R < 1 / 8)) edge (insert edge s,true)).1
  have hf := (image_endpoint G φ edge (hR := hR) P₀ hOrd s).2
  have hv : (Vertex).support = G.vertexConstraint := graphBranes_support G φ Floer.V2.Label.vertex
  rw [← hv] at hf ⊢
  exact ⟨hf,compact_native_tail_energy_gap _ Vertex Y (outgoing_transverse G φ edge hR P₀ s) hf⟩

theorem cost_ordinary
    {axes : D → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P₀ : OrdinaryStageFamily G φ axes F aL) (s : Finset E) :
    EndCost (P₀.data s) G.vertexConstraint (edgeStage s) := by
  obtain ⟨η,hη,h,_⟩ := ordinary_stage_compact_tail_energy_gap G φ P₀ s
  exact ⟨chordFiniteness G φ axes F aL P₀ s,η,hη,h⟩

theorem cost_auxiliary
    (edge : E) {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
    (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (p : HilbertParameters) (i : Finset E × Bool) :
    EndCost (Q.data p i) G.vertexConstraint
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge i).support := by
  obtain ⟨η,hη,h,_⟩ := retained_compact_image_tail_energy_gap G φ edge hR hQ p i
  exact ⟨(hQ p i).2.2.2.2.2.2.1,η,hη,h⟩

end JainFirst.Unconditional.CompactRelativeLevels
