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
public import JainFirst.Validation.OriginalCompactIndexedPrimaryThenRelative
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral
import Mathlib.Tactic.FinCases

/-! Use the six parameters of the original simultaneous selection on the three corrected rows. -/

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

local notation "Slots" => based_trips G φ edge hQ p P₀ stage RU IU RO IO IW RW
  0 0 0 0 0 0 0
local notation "Fixed" => paper_based_trips G φ edge hQ p P₀ stage RU IU RO IO IW RW
  0 0 0 0 0 0 0
local notation "Choices" => (![bu,bu',bo,bo',bt,bt'] : Fin 6 → HilbertParameters)

def SelectedAt {E : Type} [Fintype E] (T : RoundTrip E) (δ : ℝ) (z : HilbertParameters) : Prop :=
  IndexedDirection T.transverse.low T.transverse.high T.lower T.upper T.forward δ z ∧
  IndexedDirection T.transverse.low T.transverse.high T.lower T.upper T.reverse δ z

def Initial {E : Type} [Fintype E] (T : Fin 3 → RoundTrip E)
    (δ : ℝ) (z : HilbertParameters) : Prop :=
  z ∈ Members T δ ∧ ∀ j, SelectedAt (T j) δ z

theorem selected_fixed (z : HilbertParameters) (h : Initial Slots δ z) (j : Fin 3) :
    SelectedAt (Fixed j) δ z := by
  fin_cases j
  · have hs := h.2 2
    change IndexedDirection Vertex Y₂ Low (edgeStage s₁) IW δ z ∧
      IndexedDirection Vertex Y₂ Low (edgeStage s₁) RW δ z at hs
    change IndexedDirection Vertex (nativeStageBrane s₁) Low (Y₂).support RW δ z ∧
      IndexedDirection Vertex (nativeStageBrane s₁) Low (Y₂).support IW δ z
    rw [compactIncoming_support_eq edge hR s₁]
    rw [nativeTraceEndStageBrane_false_eq_nativeStageBrane edge hR small s₁] at hs
    exact ⟨hs.2,hs.1⟩
  · exact h.2 1
  · have hs := h.2 0
    change IndexedDirection Vertex (nativeStageBrane stage.val) Low (Y₁).support RU δ z ∧
      IndexedDirection Vertex (nativeStageBrane stage.val) Low (Y₁).support IU δ z at hs
    change IndexedDirection Vertex Y₁ Low (edgeStage stage.val) IU δ z ∧
      IndexedDirection Vertex Y₁ Low (edgeStage stage.val) RU δ z
    rw [compactIncoming_support_eq edge hR stage.val] at hs
    rw [nativeTraceEndStageBrane_false_eq_nativeStageBrane edge hR small stage.val]
    exact ⟨hs.2,hs.1⟩

theorem selected_rows (h : ∀ l, Initial Slots δ (Choices l)) (j : Fin 3) :
    Simultaneous (Rows j) δ := by
  have ha (l) := selected_fixed G φ edge hQ p P₀ stage RU IU RO IO IW RW _ (h l)
  fin_cases j
  · exact ⟨(ha 5 0).1,(ha 4 0).2⟩
  · exact ⟨(ha 2 1).1,(ha 3 1).2⟩
  · exact ⟨(ha 1 2).1,(ha 0 2).2⟩


end JainFirst.Unconditional.CompactChainMaps
