module

public import JainFirst.Unconditional.SelectedEdgeReplacement.Paper
public import JainFirst.Unconditional.RelativeParameterRegularity.Selected
public import JainFirst.Pairwise.NativeCylindricalSelectedComparisonRetained
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedGraphCompact
public import JainFirst.Unconditional.SelectedTerminalWitness.Moving
public import JainFirst.Unconditional.FirstTorusOrder.Choose

/-! Apply the edge implication for every proper stage of this one ordinary family. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.SelectedTerminalWitness

open SelectedEdgeReplacement JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary
  JainFirst.Unconditional.CylindricalRegularity.Aligned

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
    (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
    (p : HilbertParameters)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters}
    (P₀ : OrdinaryStageFamily G φ axes F aL)
variable {rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
    (hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hw : StageWeight G φ P₀ δ) (hReg : AllStripsRegular G φ P₀ hw)
    (hEnd : EndTupleRegular G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q p δ)
    (W : NativeCylindricalTestWindow hR) (S : RetainedSelectionWindows hQ W p δ)
    (b : Finset E → HilbertParameters)
    (hStage : ∀ s, SelectedStageParameterRegular hQ W S s (b s))
    (hWeight : OriginalPacketCylindricalWeight hQ W axes F aL δ)
    (hSigned : ∀ s, edge ∉ s → RetainedIncomingPhysicalEnds hQ W s p (b s) δ)

variable [SimplyConnectedSpace (Dart E → UnitSphere)]
variable {k : Type} [Field k] [CharP k 2] (f : E → kˣ)

def DropAt : Prop :=
  ∀ s : Finset E, edge ∉ s →
    StageExact G φ f (insert edge s) (P₀.data (insert edge s)) →
    StageExact G φ f s (P₀.data s)

include hPacket hReg hEnd hStage hWeight hSigned in
theorem drop_at (hδ₁ : δ < 1) :
    DropAt G φ edge P₀ f := by
  obtain ⟨_,_,select⟩ := FirstTorusOrder.select_trips G φ
  obtain ⟨K,v,z,h⟩ := moving_choices G φ edge hQ p W S b hStage hWeight
  intro s he
  let t : {s : Finset E // edge ∉ s} := ⟨s,he⟩
  obtain ⟨u,i,o,j,m,l,b₀,b₁,b₂,b₃,b₄,b₅,c,ht,hU,hO,hT,_⟩ :=
    select edge hQ p P₀ t hPacket hw hReg hEnd W hWeight
  exact edge_replacement G φ edge hQ p P₀ t u i o j m l b₀ b₁ b₂ b₃ b₄ b₅ c hPacket
    hw hReg hEnd W S (b s) (hStage s) hWeight ht hU hO hT f (K t) (v t) z hδ₁
    (h t).1 (h t).2
    (selectedIncomingCompactification_of_signed hQ W S s (b s) (hStage s) (hSigned s))

end JainFirst.Unconditional.SelectedTerminalWitness
