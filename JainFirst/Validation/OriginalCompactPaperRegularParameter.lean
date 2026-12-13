module

public import JainFirst.Unconditional.RelativeParameterRegularity.CompactSelected
public import JainFirst.Unconditional.CompactCompositionFrames.Outgoing
import all JainFirst.Floer.ContinuationCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral

/-!
# One regular relative tuple for the graph's three one-sided retracts

The conventional six family names here follow the original six supplied
arguments, not an ordering of the three bases. A compact family lists its
negative (output) end first. The pairs at the two windows are therefore
RW/IW, RO/IO, IU/RU. The bases are the selected incoming sphere at the
inserted stage, the selected outgoing sphere and the uninserted ordinary
torus. We intersect these requirements before choosing the relative tuple.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti TopologicalSpace Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.RelativeParameterRegularity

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
local notation "Triple" => HilbertParameters × HilbertParameters × HilbertParameters

/-- The stage list, endpoints, common weight, six directed parameters
and the prescribed radius precede the choice. The conclusion holds for
all full chord pairs and all nonnegative necks with that one tuple. -/
theorem exists_paper_regular_compact_parameter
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
    (hEnd : EndTupleRegular G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q p δ)
    {axes : D → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters}
    (P₀ : OrdinaryStageFamily G φ axes F aL)
    (hWeight : OrdinaryStageAllStagesAdmissible G φ P₀ δ)
    {rate : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hw : StageWeight G φ P₀ δ) (hReg : AllStripsRegular G φ P₀ hw)
    {ι : Type} [Finite ι] (stages : ι → {s : Finset E // edge ∉ s})
    (RU : ∀ i, CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge (stages i).val 1)) (P₀.data (stages i).val))
    (IU : ∀ i, CompactContinuationFamily (E := E)
      (P₀.data (stages i).val) (Q.data p (endIndex edge (stages i).val 1)))
    (RO : ∀ i, CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge (stages i).val 0))
      (JainFirst.Unconditional.CompactCompositionFrames.imageDatum G φ edge hR P₀ (stages i).val))
    (IO : ∀ i, CompactContinuationFamily (E := E)
      (JainFirst.Unconditional.CompactCompositionFrames.imageDatum G φ edge hR P₀ (stages i).val)
      (Q.data p (endIndex edge (stages i).val 0)))
    (IW : ∀ i, CompactContinuationFamily (E := E)
      (P₀.data (insert edge (stages i).val)) (Q.data p (endIndex edge (stages i).val 2)))
    (RW : ∀ i, CompactContinuationFamily (E := E)
      (Q.data p (endIndex edge (stages i).val 2)) (P₀.data (insert edge (stages i).val)))
    (bu bu' bo bo' bt bt' : ι → HilbertParameters)
    {ρ : ℝ} (hρ : 0 < ρ) :
    ∃ c ∈ Metric.ball (0 : Triple) ρ, ∀ i : ι,
      let s := (stages i).val
      let U₀ := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 2)
      let O₀ := nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge (endIndex edge s 0)
      CompactFibreRegular Vertex U₀ (RW i) (IW i) (bt' i) (bt i) δ
        G.vertexConstraint U₀.support c.1 ∧
      CompactFibreRegular Vertex O₀ (RO i) (IO i) (bo i) (bo' i) δ
        G.vertexConstraint O₀.support c.2.1 ∧
      CompactFibreRegular Vertex (nativeStageBrane s)
        (IU i) (RU i) (bu' i) (bu i) δ G.vertexConstraint (edgeStage s) c.2.2 := by
  let upper := fun i k ↦ nativeTraceEndStageBrane hR (Fact.out (p := R < 1 / 8)) edge
    (endIndex edge (stages i).val k)
  refine exists_compact_triple
    (fun i ↦ CompactFibreRegular Vertex (upper i 2) (RW i) (IW i) (bt' i) (bt i) δ
      G.vertexConstraint (upper i 2).support)
    (fun i ↦ CompactFibreRegular Vertex (upper i 0) (RO i) (IO i) (bo i) (bo' i) δ
      G.vertexConstraint (upper i 0).support)
    (fun i ↦ CompactFibreRegular Vertex (nativeStageBrane (stages i).val)
      (IU i) (RU i) (bu' i) (bu i) δ G.vertexConstraint (edgeStage (stages i).val))
    ?_ ?_ ?_ hρ
  · intro i
    exact residual_selected_sphere G φ edge hQ hSpec hRate p _ hEnd (stages i).val 2 rfl
      (RW i) (IW i) (bt' i) (bt i)
  · intro i
    exact residual_selected_sphere G φ edge hQ hSpec hRate p _ hEnd (stages i).val 0 rfl
      (RO i) (IO i) (bo i) (bo' i)
  · intro i
    exact residual_selected_torus G φ P₀ hWeight (stages i).val hPacket hw hReg
      (IU i) (RU i) (bu' i) (bu i)

end JainFirst.Unconditional.RelativeParameterRegularity

/-- info: 'JainFirst.Unconditional.RelativeParameterRegularity.exists_paper_regular_compact_parameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.RelativeParameterRegularity.exists_paper_regular_compact_parameter
