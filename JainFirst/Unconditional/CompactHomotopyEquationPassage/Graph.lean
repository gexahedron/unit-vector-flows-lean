module

public import JainFirst.Unconditional.CompactHomotopyEquationPassage.Application
public import JainFirst.Unconditional.RelativeParameterRegularity.CompactSelected
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral

/-!
# Local limits for the three chosen compact comparisons

For each of the two sphere problems and the ordinary torus we retain
the selected pair of directed members and the original relative parameter.
No endpoint or brane is reconstructed from a limiting chart.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactHomotopyEquationPassage

open CompactHomotopySmallEnergy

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
set_option maxHeartbeats 5400000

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

/-- Every local limit of the prescribed type, with one common positive
concentration threshold for the three problems. -/
theorem selected_compact_equation_passage
    (edge : E) {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
    (p : HilbertParameters)
    {axes : D → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters}
    (P₀ : OrdinaryStageFamily G φ axes F aL)
    (stage : {s : Finset E // edge ∉ s})
    {image : StripData (sphereProductForm (Dart E))}
    (RU : CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge stage.val 1)) (P₀.data stage.val))
    (IU : CompactContinuationFamily (E := E)
      (P₀.data stage.val) (Q.data p (endIndex edge stage.val 1)))
    (RO : CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge stage.val 0)) image)
    (IO : CompactContinuationFamily (E := E)
      image (Q.data p (endIndex edge stage.val 0)))
    (IW : CompactContinuationFamily (E := E)
      (P₀.data (insert edge stage.val)) (Q.data p (endIndex edge stage.val 2)))
    (RW : CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge stage.val 2)) (P₀.data (insert edge stage.val)))
    (bu bu' bo bo' bt bt' : HilbertParameters)
    (c : Triple) :
    ∃ d > 0,
      let s := stage.val
      let U₀ := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 1)
      let O₀ := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 0)
      AllPassages RU IU bu bu' c.1 G.vertexConstraint U₀.support d ∧
      AllPassages RO IO bo bo' c.2.1 G.vertexConstraint O₀.support d ∧
      AllPassages IW RW bt bt' c.2.2 G.vertexConstraint (edgeStage (insert edge s)) d := by
  let s := stage.val
  let U₀ := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 1)
  let O₀ := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 0)
  let T₀ := nativeStageBrane (insert edge s)
  let _ : (Vertex).model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : U₀.model.Boundaryless := inferInstanceAs (nativeStageModel (endIndex edge s 1).1).Boundaryless
  let _ : O₀.model.Boundaryless := inferInstanceAs (nativeStageModel (endIndex edge s 0).1).Boundaryless
  let _ : T₀.model.Boundaryless := inferInstanceAs (nativeStageModel (insert edge s)).Boundaryless
  have hV := Floer.V4.graphBranes_valid G φ Floer.V2.Label.vertex
  have hv : (Vertex).support = G.vertexConstraint := graphBranes_support G φ Floer.V2.Label.vertex
  have ht : T₀.support = edgeStage (insert edge s) := nativeStageBrane_support _
  obtain ⟨d,hd,C,hC,h⟩ := selected_compact_small_energy G φ edge
    (hR := hR) (Q := Q) p P₀ stage RU IU RO IO IW RW bu bu' bo bo' bt bt' c
  obtain ⟨hU,hO,hT⟩ := h
  change AllNecks RU IU bu bu' c.1 G.vertexConstraint U₀.support d C at hU
  change AllNecks RO IO bo bo' c.2.1 G.vertexConstraint O₀.support d C at hO
  change AllNecks IW RW bt bt' c.2.2 G.vertexConstraint (edgeStage (insert edge s)) d C at hT
  rw [← hv] at hU hO hT
  rw [← ht] at hT
  have hu := of_small_energy RU IU bu bu' c.1 Vertex U₀ hV
    (nativeTraceEndStageBrane_valid hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 1)) hd hC hU
  have ho := of_small_energy RO IO bo bo' c.2.1 Vertex O₀ hV
    (nativeTraceEndStageBrane_valid hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 0)) hd hC hO
  have ht' := of_small_energy IW RW bt bt' c.2.2 Vertex T₀ hV
    (nativeStageBrane_valid (insert edge s)) hd hC hT
  rw [hv] at hu ho ht'
  rw [ht] at ht'
  exact ⟨d/2,half_pos hd,hu,ho,ht'⟩

end JainFirst.Unconditional.CompactHomotopyEquationPassage
