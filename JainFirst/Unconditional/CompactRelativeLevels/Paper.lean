module

public import JainFirst.Unconditional.CompactRelativeLevels.Uniform
public import JainFirst.Unconditional.CompactRelativeLevels.Costs
public import JainFirst.Unconditional.CompactHomotopySmallEnergy.Paper
public import JainFirst.Unconditional.CompactCompositionInverse.Endpoints
public import JainFirst.Unconditional.FixedContinuationEnergy.Selected
public import JainFirst.Validation.OriginalCompactPaperRegularParameter
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral

/-! One positive concentration cutoff and a positive cost on each retained
trip. All estimates are uniform before the input sequence and its index are fixed. -/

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


theorem paper_compact_relative_levels
    (edge : E) {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
    (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    {δ : ℝ}
    (p : HilbertParameters)
    {axes : D → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters}
    (P₀ : OrdinaryStageFamily G φ axes F aL)
    (hOrd : OrdinaryStageAllStagesAdmissible G φ P₀ δ)
    (stage : {s : Finset E // edge ∉ s})
    (RU : CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge stage.val 1)) (P₀.data stage.val))
    (IU : CompactContinuationFamily (E := E)
      (P₀.data stage.val) (Q.data p (endIndex edge stage.val 1)))
    (RO : CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge stage.val 0)) (imageDatum G φ edge hR P₀ stage.val))
    (IO : CompactContinuationFamily (E := E)
      (imageDatum G φ edge hR P₀ stage.val) (Q.data p (endIndex edge stage.val 0)))
    (IW : CompactContinuationFamily (E := E)
      (P₀.data (insert edge stage.val)) (Q.data p (endIndex edge stage.val 2)))
    (RW : CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge stage.val 2)) (P₀.data (insert edge stage.val)))
    (bu bu' bo bo' bt bt' : HilbertParameters)
    (c : Triple) :
    ∃ d > 0,
      let s := stage.val
      let U₀ := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 2)
      let O₀ := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 0)
      (∃ χ > 0, AllLevels RW IW bt' bt c.1 G.vertexConstraint U₀.support d χ) ∧
      (∃ χ > 0, AllLevels RO IO bo bo' c.2.1 G.vertexConstraint O₀.support d χ) ∧
      (∃ χ > 0, AllLevels IU RU bu' bu c.2.2 G.vertexConstraint (edgeStage s) d χ) := by
  let s := stage.val
  let U₀ := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 2)
  let O₀ := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 0)
  let T₀ := nativeStageBrane s
  let _ : (Vertex).model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : U₀.model.Boundaryless := inferInstanceAs (nativeStageModel (endIndex edge s 2).1).Boundaryless
  let _ : O₀.model.Boundaryless := inferInstanceAs (nativeStageModel (endIndex edge s 0).1).Boundaryless
  let _ : T₀.model.Boundaryless := inferInstanceAs (nativeStageModel s).Boundaryless
  have hV := Floer.V4.graphBranes_valid G φ Floer.V2.Label.vertex
  have hv : (Vertex).support = G.vertexConstraint := graphBranes_support G φ Floer.V2.Label.vertex
  have ht : T₀.support = edgeStage s := nativeStageBrane_support _
  obtain ⟨d,hd,C,hC,h⟩ := paper_compact_small_energy G φ edge
    (hR := hR) (Q := Q) p P₀ stage RU IU RO IO IW RW bu bu' bo bo' bt bt' c
  obtain ⟨hU,hO,hT⟩ := h
  change AllNecks RW IW bt' bt c.1 G.vertexConstraint U₀.support d C at hU
  change AllNecks RO IO bo bo' c.2.1 G.vertexConstraint O₀.support d C at hO
  change AllNecks IU RU bu' bu c.2.2 G.vertexConstraint (edgeStage s) d C at hT
  have hw := cost_auxiliary G φ edge hQ p
  have wu := hw (endIndex edge s 2)
  have wo := hw (endIndex edge s 0)
  have wt := hw (endIndex edge s 1)
  have ou := cost_ordinary G φ P₀ (insert edge s)
  have oo := cost_image G φ edge hR P₀ hOrd s
  have ot := cost_ordinary G φ P₀ s
  have hupp : U₀.support = edgeStage (insert edge s) :=
    NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR (insert edge s)
  have htupp :
      (nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 1)).support =
        edgeStage s :=
    NativeSelectedContinuationFredholm.compactIncoming_support_eq edge hR s
  rw [← hupp] at ou
  rw [htupp] at wt
  rw [← hv] at hU hO hT wu wo wt ou oo ot
  rw [← ht] at hT wt ot
  have hu := all_levels RW IW bt' bt c.1 hd hC Vertex U₀ hV
    (nativeTraceEndStageBrane_valid hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 2)) hU wu ou
  have ho := all_levels RO IO bo bo' c.2.1 hd hC Vertex O₀ hV
    (nativeTraceEndStageBrane_valid hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 0)) hO wo oo
  have ht' := all_levels IU RU bu' bu c.2.2 hd hC Vertex T₀ hV
    (nativeStageBrane_valid s) hT ot wt
  rw [hv] at hu ho ht'
  rw [ht] at ht'
  exact ⟨d/2,half_pos hd,hu,ho,ht'⟩

end JainFirst.Unconditional.CompactRelativeLevels
