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
public import JainFirst.Unconditional.CompactChainMaps.Paper
public import JainFirst.Unconditional.CompactCompositionCoverage.Paper
public import JainFirst.Unconditional.CompactEndCoverage.Paper
public import JainFirst.Unconditional.CompactBasedHomotopies.Apply
public import JainFirst.Unconditional.CompactBasedHomotopies.Paper
public import JainFirst.Unconditional.SelectedTorusError.Count
public import JainFirst.Unconditional.SelectedTorusError.Gauge
public import JainFirst.Unconditional.SelectedTorusError.Paper
public import JainFirst.Unconditional.FirstTorusOrder.Receiver
public import JainFirst.Unconditional.FirstTorusOrder.Paper
public import JainFirst.Unconditional.FirstTorusOrder.Order
public import JainFirst.Unconditional.FirstTorusOrder.Choose
public import JainFirst.Unconditional.ContinuationData.CompactPairs
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral
import Mathlib.Tactic.FinCases

/-! Apply the order comparison at a common height with every order's own regular ordinary member. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.FirstTorusOrder

open SelectedTorusError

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
set_option maxHeartbeats 20000000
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

variable {rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    [rigid : ∀ i o : HamiltonianChord (F.data aL)
      (NativeTorusWeights.nativeLabels false) (NativeTorusWeights.nativeLabels true),
      Fintype (SplitProduct.IsolatedStrip i o)]
    {k : Type} [Field k] [CharP k 2]

local notation "small" => Fact.out (p := R < 1 / 8)
local notation "initialStage" => (⟨∅,Finset.notMem_empty edge⟩ : {s : Finset E // edge ∉ s})
local notation "bound" => Nat.card (HamiltonianChord (Q.data p (∅,false)) G.vertexConstraint
  (edgeStage (∅ : Finset E))) ≤ 4 ^ Fintype.card V

def Simultaneous (η : ℝ) : Prop :=
  ∀ j, ∃ θ, η < θ ∧ Selects G (orders G φ j) θ

theorem simultaneous : ∃ η > 0, Simultaneous G φ η := by
  choose b hb h using fun j ↦ select_trips G (orders G φ j)
  have he : ∀ᶠ η : ℝ in 𝓝 0, ∀ j, η < b j :=
    Filter.eventually_all.mpr fun j ↦ eventually_lt_nhds (hb j)
  have hp : ∀ᶠ η : ℝ in 𝓝[>] 0, 0 < η := self_mem_nhdsWithin
  obtain ⟨η,hη,hb'⟩ := (hp.and (he.filter_mono nhdsWithin_le_nhds)).exists
  exact ⟨η,hη,fun j ↦ ⟨b j,hb' j,h j⟩⟩

variable (Q F aL) in
def Prepared (δ η : ℝ) : Prop :=
  ∃ (hM : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
        (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (ax : Dart E → Vec3) (P : OrdinaryStageFamily G φ ax F aL)
    (hw : StageWeight G φ P δ) (W : NativeCylindricalTestWindow hR)
    (S : RetainedSelectionWindows hM W p δ) (b : HilbertParameters),
    AllStripsRegular G φ P hw ∧
    EndTupleRegular G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q p δ ∧
    OriginalPacketCylindricalWeight hM W ax F aL δ ∧
    SelectedStageParameterRegular hM W S ∅ b ∧
    Eligible G φ edge (Q := Q) p P initialStage η

variable [SimplyConnectedSpace (Dart E → UnitSphere)]

include hPacket in
theorem receive_at {η θ : ℝ} (h : Prepared G φ edge Q p F aL δ η)
    (hle : η < θ) (hs : Selects G φ θ) (hn : bound) (f : E → kˣ) :
    Received G φ hR small edge f (Q.data p (∅,false)) (vertexSum G φ F aL f) := by
  obtain ⟨hM,ax,P,hw,W,S,b,hg,he,hc,hb,_,h₀,h₁⟩ := h
  obtain ⟨u,i,o,j,m,l,b₀,b₁,b₂,b₃,b₄,b₅,c,ht,hU,hO,hT,hA⟩ :=
    hs edge hM p P initialStage hPacket hw hg he W hc
  exact receives G φ edge hM p P initialStage u i o j m l b₀ b₁ b₂ b₃ b₄ b₅ c hPacket
    hw hg he W S b hb rfl
    (hA ⟨rfl,fun t ht x ↦ (h₀ t ht x).trans hle.le,
      fun t ht x ↦ (h₁ t ht x).trans hle.le⟩) hn hc ht hU hO hT f

include hPacket in
theorem selected_incidence_order {η : ℝ} (hs : Simultaneous G φ η)
    (h : ∀ j, Prepared G (orders G φ j) edge Q p F aL δ η)
    (hn : bound) (f : E → kˣ) :
    Invariant G φ F aL f := by
  refine incidence_order G φ hR small edge f (Q.data p (∅,false)) ?_
  intro j
  obtain ⟨θ,hθ,hj⟩ := hs j
  exact receive_at G (orders G φ j) edge p hPacket (h j) hθ hj hn f

end JainFirst.Unconditional.FirstTorusOrder
