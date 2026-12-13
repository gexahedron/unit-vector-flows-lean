module

public import JainFirst.Unconditional.CompactRelativeEnergy.Energy
public import JainFirst.Unconditional.CompactCompositionInverse.Endpoints
public import JainFirst.Unconditional.FixedContinuationEnergy.Selected
public import JainFirst.Validation.OriginalCompactPaperRegularParameter
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral

/-!
# Fixed-index energy for the three compact comparisons in v2

The same tuple and six members are used for every nonnegative neck.
Only the outer branes enter the signed area of a based solution.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.CompactRelativeEnergy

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

local instance : SimplyConnectedSpace (Dart E → UnitSphere) :=
  GraphCoefficients.NativeStageArea.compactStageAmbient_simplyConnected (E := E)

/-- On every ordered full outer chord pair, the energy bound for a
state index is uniform in the length, including the identity face. -/
theorem paper_compact_relative_energy
    (edge : E) {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
    (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    {δ : ℝ}
    (hSpec : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (hRate : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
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
    (c : Triple) {ρ : ℝ} (hc : c ∈ Metric.ball (0 : Triple) ρ)
    (hreg :
      let s := stage.val
      let U₀ := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 2)
      let O₀ := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 0)
      CompactFibreRegular Vertex U₀ RW IW bt' bt δ G.vertexConstraint U₀.support c.1 ∧
      CompactFibreRegular Vertex O₀ RO IO bo bo' δ G.vertexConstraint O₀.support c.2.1 ∧
      CompactFibreRegular Vertex (nativeStageBrane s) IU RU bu' bu δ
        G.vertexConstraint (edgeStage s) c.2.2) :
    let s := stage.val
    let U₀ := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 2)
    let O₀ := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 0)
    EnergyBound Vertex U₀ RW IW bt' bt c.1 δ G.vertexConstraint U₀.support ∧
    EnergyBound Vertex O₀ RO IO bo bo' c.2.1 δ G.vertexConstraint O₀.support ∧
    EnergyBound Vertex (nativeStageBrane s) IU RU bu' bu c.2.2 δ G.vertexConstraint (edgeStage s) := by
  let s := stage.val
  let U₀ := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 2)
  let O₀ := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 0)
  let T₀ := nativeStageBrane s
  let _ : (Vertex).model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : U₀.model.Boundaryless := inferInstanceAs (nativeStageModel (endIndex edge s 2).1).Boundaryless
  let _ : O₀.model.Boundaryless := inferInstanceAs (nativeStageModel (endIndex edge s 0).1).Boundaryless
  let _ : T₀.model.Boundaryless := inferInstanceAs (nativeStageModel s).Boundaryless
  have hV := Floer.V4.graphBranes_valid G φ Floer.V2.Label.vertex
  let _ : Nonempty (Dart E) := ⟨(edge,false)⟩
  have hv := graphBranes_support G φ Floer.V2.Label.vertex
  have hw := selected_endpoint G φ edge hQ p hSpec hRate
  have hT := ordinary_endpoint G φ P₀ hOrd s
  rw [Metric.mem_ball,dist_zero_right] at hc
  have hu : c.1 ∈ Metric.closedBall (0 : Λ) ρ := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_fst_le c).trans hc.le
  have ho : c.2.1 ∈ Metric.closedBall (0 : Λ) ρ := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_fst_le c.2).trans ((norm_snd_le c).trans hc.le)
  have ht : c.2.2 ∈ Metric.closedBall (0 : Λ) ρ := by
    rw [Metric.mem_closedBall,dist_zero_right]
    exact (norm_snd_le c.2).trans ((norm_snd_le c).trans hc.le)
  obtain ⟨hU,hO,hR'⟩ := hreg
  exact ⟨all_necks_energy Vertex U₀ RW IW bt' bt c.1 δ hv rfl hV
      (nativeTraceEndStageBrane_valid hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 2))
      (vertex_calibrated G φ)
      (trace_calibrated G φ hR (Fact.out (p := R < 1 / 8)) edge
        (Q.data p (endIndex edge s 2)) (endIndex edge s 2))
      (hw (endIndex edge s 2)).1 hU hu,
    all_necks_energy Vertex O₀ RO IO bo bo' c.2.1 δ hv rfl hV
      (nativeTraceEndStageBrane_valid hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 0))
      (vertex_calibrated G φ)
      (trace_calibrated G φ hR (Fact.out (p := R < 1 / 8)) edge
        (Q.data p (endIndex edge s 0)) (endIndex edge s 0))
      (hw (endIndex edge s 0)).1 hO ho,
    all_necks_energy Vertex T₀ IU RU bu' bu c.2.2 δ hv (nativeStageBrane_support s)
      hV (nativeStageBrane_valid s) (vertex_calibrated G φ) (stage_calibrated G φ s)
      hT.1 hR' ht⟩

end JainFirst.Unconditional.CompactRelativeEnergy
