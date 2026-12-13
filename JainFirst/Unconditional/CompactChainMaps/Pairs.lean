module

public import JainFirst.Unconditional.CompactCompositionFrames.Three
public import JainFirst.Unconditional.CompactCompositionError.RoundTrip
public import JainFirst.Unconditional.ContinuationBreakingFrames.ClassEnds
public import JainFirst.Validation.OriginalCompactPaperComposition
public import JainFirst.Unconditional.CompactChainMaps.ImageFinite
public import JainFirst.Unconditional.CompactChainMaps.Image
public import JainFirst.Unconditional.CompactChainMaps.Sides
public import JainFirst.Unconditional.CompactChainMaps.Character
public import JainFirst.Unconditional.ContinuationEndpointCompactness.FixedCompactSelected
public import JainFirst.Unconditional.ContinuationBoundaryWeights.CompactPhysicalUpperSupport
public import JainFirst.Unconditional.FixedContinuationEnergy.Outgoing
public import JainFirst.Unconditional.FixedContinuationEnergy.Vertex
public import JainFirst.Unconditional.RelativeIdentityRegularity.CompactSpheres
public import JainFirst.Unconditional.CompactChainMaps.Endpoints
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral
import Mathlib.Tactic.FinCases

/-! Present all three based trips on their literal lower and upper analytic labels. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.CompactChainMaps

open CompactCompositionFrames CompactCompositionInverse ContinuationWeight
  Native.StripAnalysis FixedContinuationEnergy RelativeIdentityRegularity
  ContinuationEndpointCompactness ContinuationBoundaryWeights
  JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.NativeSelectedContinuationSection
  JainFirst.Pairwise.NativeCylindricalSelectedAllStripRegularity
  JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.GraphCoefficients
  CylindricalEndBlocks SelectedWeight StageRegularity

open JainFirst.Floer TauCeti.Floer
open JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationPreglueResidual
  JainFirst.Unconditional.CompactCompositionError
  JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport
  JainFirst.Pairwise.NativeCylindricalGraph
open JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers
open JainFirst.Analysis JainFirst.Pairwise.GraphTrace
  JainFirst.Unconditional.CylindricalEndData.Selection

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option Elab.async false
set_option quotPrecheck false
set_option synthInstance.maxSize 2300
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 9600000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 4608

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (edge : E) {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
    (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (p : HilbertParameters)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters}
    (P₀ : OrdinaryStageFamily G φ axes F aL)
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
    (c : HilbertParameters × HilbertParameters × HilbertParameters)
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y₀" => nativeTraceEndStageBrane hR small edge (endIndex edge stage.val 0)
local notation "Y₂" => nativeTraceEndStageBrane hR small edge (insert edge stage.val,false)
local notation "s₁" => insert edge stage.val
local notation "Vertex" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "Y₁" => nativeTraceEndStageBrane hR small edge (stage.val,false)
local notation "Rows" => paper_based_trips G φ edge hQ p P₀ stage RU IU RO IO IW RW
  bu bu' bo bo' bt bt' c
local notation "BaseEnd" => paper_based_outer G φ edge hQ p P₀ stage RU IU RO IO IW RW
  bu bu' bo bo' bt bt' c
local notation "Low" => G.vertexConstraint
local notation "MiddleO" => imageDatum G φ edge hR P₀ stage.val
local notation "Ac" k:max => Q.data p (endIndex edge stage.val k)
local notation "RowsArgs" => (RU,IU,RO,IO,IW,RW)

variable {rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hw : StageWeight G φ P₀ δ) (hReg : AllStripsRegular G φ P₀ hw)
    (hSpec : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (hEnd : EndTupleRegular G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q p δ)
    (W : NativeCylindricalTestWindow hR) (S : RetainedSelectionWindows hQ W p δ)
    (b : HilbertParameters) (hStage : SelectedStageParameterRegular hQ W S stage.val b)

def GoodPair {E : Type} [Fintype E] (T : RoundTrip E) (δ : ℝ) : Prop :=
  GoodEndpoint T.transverse.low T.transverse.high T.lower T.upper T.base δ ∧
  GoodEndpoint T.transverse.low T.transverse.high T.lower T.upper T.middle δ

include hPacket hReg hSpec hEnd hStage in
theorem physical_pairs (j : Fin 3) : GoodPair (Rows j) δ := by
  have ha := selected_good G φ edge hQ p stage hSpec hEnd W S b hStage
  have ho := ordinary_good G φ P₀ hPacket hw hReg
  fin_cases j
  · change GoodEndpoint Vertex (nativeStageBrane s₁) Low (Y₂).support (Ac 2) δ ∧
      GoodEndpoint Vertex (nativeStageBrane s₁) Low (Y₂).support (P₀.data s₁) δ
    have hu : GoodEndpoint Vertex Y₂ Low (Y₂).support (Ac 2) δ := ha 2
    rw [compactIncoming_support_eq edge hR s₁] at hu ⊢
    rw [nativeTraceEndStageBrane_false_eq_nativeStageBrane edge hR small s₁] at hu
    exact ⟨hu,ho s₁⟩
  · exact ⟨ha 0,image_good (hR := hR) G φ edge P₀ stage hPacket hw hReg⟩
  · change GoodEndpoint Vertex Y₁ Low (edgeStage stage.val) (P₀.data stage.val) δ ∧
      GoodEndpoint Vertex Y₁ Low (edgeStage stage.val) (Ac 1) δ
    have ht : GoodEndpoint Vertex Y₁ Low (Y₁).support (Ac 1) δ := ha 1
    rw [compactIncoming_support_eq edge hR stage.val] at ht
    rw [nativeTraceEndStageBrane_false_eq_nativeStageBrane edge hR small stage.val] at ht ⊢
    exact ⟨ho stage.val,ht⟩

theorem physical_calibration (j : Fin 3) :
    Calibrated (Rows j).transverse.low ∧ Calibrated (Rows j).transverse.high ∧
    EvenWinding (Rows j).transverse.low ∧ EvenWinding (Rows j).transverse.high := by
  fin_cases j
  · exact ⟨vertex_calibrated G φ,stage_calibrated G φ s₁,vertex_even G φ,stage_even G φ s₁⟩
  · exact ⟨vertex_calibrated G φ,trace_calibrated G φ hR small edge (P₀.data s₁)
      (endIndex edge stage.val 0),vertex_even G φ,trace_even G φ hR small edge (P₀.data s₁)
        (endIndex edge stage.val 0)⟩
  · exact ⟨vertex_calibrated G φ,trace_calibrated G φ hR small edge (P₀.data stage.val)
      (endIndex edge stage.val 1),vertex_even G φ,trace_even G φ hR small edge (P₀.data stage.val)
        (endIndex edge stage.val 1)⟩


end JainFirst.Unconditional.CompactChainMaps
