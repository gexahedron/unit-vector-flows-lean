module

public import JainFirst.Unconditional.FirstTorusOrder.Selected
public import JainFirst.Pairwise.NearbyTransverseHeight
public import JainFirst.Pairwise.TrineHeightData
public import JainFirst.Unconditional.CylindricalEndData.Selection.CommonTorusEnd
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedGraphCompact
public import JainFirst.Unconditional.StageRegularity.Main.AllStrips
public import JainFirst.Unconditional.SelectedWeight.Main
public import JainFirst.Unconditional.SelectedGraphIntersection.Height
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData

/-! Obtain all the cylindrical choices for a single order at a shared end parameter. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.SelectedGraphIntersection

open FirstTorusOrder JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary
  JainFirst.Unconditional.CylindricalRegularity.Aligned

open JainFirst.Pairwise.TrineAmbient JainFirst.Floer.SplitProduct
open CompactBasedHomotopies

open CompactChainMaps CompactEndInverse CompactEndResidual
  CompactHomotopySmallEnergy RelativeParameterRegularity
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
set_option maxHeartbeats 18600000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 4608

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (edge : E) {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
    {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
    {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}

local notation "Pt" => (Dart E → UnitSphere)
local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "𝒪" => orders G φ
local notation "IV" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "bound" Q:max => Nat.card (HamiltonianChord Q G.vertexConstraint
  (edgeStage (∅ : Finset E))) ≤ 4 ^ Fintype.card V

variable (W : NativeCylindricalTestWindow hR) {ε : ℝ}

variable (Q) in
def Picked (p : HilbertParameters) (axes : Dart E → Vec3)
    (F : TrineKleinHilbertHeightFamily ε) (aL : HilbertParameters) (δ : ℝ) : Prop :=
  ∃ hQ : EndMembers G φ edge hRef Up hUp hR a U Q,
    EndTupleRegular G φ edge hRef Up hUp hR a U Q p δ ∧
    OriginalPacketCylindricalWeight hQ W axes F aL δ ∧
    ∃ (S : RetainedSelectionWindows hQ W p δ) (b : Finset E → HilbertParameters),
      (∀ s, SelectedStageParameterRegular hQ W S s (b s)) ∧
      ∀ s, edge ∉ s → RetainedIncomingPhysicalEnds hQ W s p (b s) δ

theorem order_cap
    (hQ : EndMembers G φ edge hRef Up hUp hR a U Q)
    (hU : EndCollar G edge hRef Up hUp hR a U)
    (axes : Dart E → Vec3) (ha : GenericHeightAxes G φ axes)
    (hε : 0 < ε) (hπ : ε < Real.pi) :
    ∃ β > (0 : ℝ), ∀ δ : ℝ, 0 < δ → δ < β →
      ∀ (F : TrineKleinHilbertHeightFamily ε) (aL p : HilbertParameters),
      EndTupleRegular G φ edge hRef Up hUp hR a U Q p δ →
        Picked G φ edge Q W p axes F aL δ := by
  obtain ⟨βA,hβA,hA⟩ := exists_completeAllStripPickingCap hQ W hU axes ha hε hπ
  obtain ⟨βI,hβI,hI⟩ := retained_incoming_signedPhysical_jointCap hQ W hU
  refine ⟨min βA βI,lt_min hβA hβI,?_⟩
  intro δ hδ hl F aL p hEnd
  obtain ⟨hWeight,hStat,hCross⟩ := hA δ hδ (lt_min_iff.mp hl).1 F aL
  obtain ⟨S⟩ := selectionWindows_of_jointWindowWeight hQ W hWeight.2.1 p
  obtain ⟨b,_,hReg⟩ :=
    select_regularMembers_at_retainedWeight hQ W hδ hWeight p hEnd hStat (hCross p) S
      (fun _ ↦ Set.univ) (fun _ ↦ isOpen_univ) (fun _ ↦ univ_nonempty)
  exact ⟨hQ,hEnd,hWeight,S,b,hReg,fun s he ↦ hI δ (lt_min_iff.mp hl).2 s he p (b s)⟩

end JainFirst.Unconditional.SelectedGraphIntersection
