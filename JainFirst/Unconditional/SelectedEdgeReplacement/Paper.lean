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
public import JainFirst.Unconditional.SelectedEdgeReplacement.Apply
public import JainFirst.Unconditional.SelectedEdgeReplacement.Transfer
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral
import Mathlib.Tactic.FinCases

/-! Edge replacement for the selected ordinary graph counts. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.SelectedEdgeReplacement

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
local notation "Y₂" => nativeTraceEndStageBrane hR small edge (endIndex edge stage.val 2)
local notation "s₁" => insert edge stage.val
local notation "Vertex" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "Y₁" => nativeTraceEndStageBrane hR small edge (endIndex edge stage.val 1)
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


local notation "hLab" => row_labels G φ edge hQ p P₀ stage RU IU RO IO IW RW
  bu bu' bo bo' bt bt' c
local notation "wt" => row_coefficient G φ edge hQ p P₀ stage RU IU RO IO IW RW
  bu bu' bo bo' bt bt' c


local notation "endProp" j:max w:max => EndExact G φ hR small edge w
  (endIndex edge stage.val j) (Ac j)
local notation "raw" s:max w:max => StageExact G φ w s (P₀.data s)

open JainFirst.Pairwise.NativeCylindricalSelectedComparison
  JainFirst.Pairwise.NativeCylindricalIndexTwoBoundary
  JainFirst.Unconditional.CylindricalRegularity.Aligned

local notation "cylChord" => HamiltonianChord (retainedData hQ W p stage.val b)
  (NativeCylindricalSelectedComparison.movingLowerTrack G edge
    (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge)
    (NativeCylindricalAdmissible.bufferedWindow W) a false chordStart)
  (upperBrane edge hR stage.val).support

include hPacket hEnd hReg hStage in
theorem edge_replacement
    [SimplyConnectedSpace (Dart E → UnitSphere)]
    (hWeight : OriginalPacketCylindricalWeight hQ W axes F aL δ)
    (hSel : ∀ l, Initial Slots δ (Choices l))
    (hU : CompactFibreRegular Vertex Y₂ RW IW bt' bt δ G.vertexConstraint (Y₂).support c.1)
    (hO : CompactFibreRegular Vertex Y₀ RO IO bo bo' δ G.vertexConstraint (Y₀).support c.2.1)
    (hT : CompactFibreRegular Vertex (nativeStageBrane stage.val) IU RU bu' bu δ
      G.vertexConstraint (edgeStage stage.val) c.2.2)
    {k : Type} [Field k] [CharP k 2] (f : E → kˣ)
    (K : ∀ d : Bool, NativeCylindricalSelectedComparison.Family G φ edge
      (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR
      (NativeCylindricalAdmissible.bufferedWindow W) stage.val a
      (retainedData hQ W p stage.val b) d)
    (v : Bool → HilbertParameters) (z : HilbertParameters × HilbertParameters)
    (hδ₁ : δ < 1)
    (hC : ∀ d, SelectedMovingFamilyRegularWithGeometry hQ W stage.val p b (K d) δ (v d))
    (hZ : ∀ i o : cylChord, MovingFibreRegular hQ W stage.val p b (K false) (K true)
      (v false) (v true) (input := i) (output := o) S hStage
      (fun _ ↦ stage.property) hWeight.1.1.1 (hWeight.2.2.2.2.2.1 stage.val)
      (hWeight.2.2.2.2.2.2.1 stage.val stage.property) z)
    (hComp : SelectedIncomingCompactification hQ W S stage.val b) :
    raw (insert edge stage.val) f → raw stage.val f :=
  apply_drops G φ edge hQ p P₀ stage RU IU RO IO IW RW bu bu' bo bo' bt bt' c
    hPacket hw hReg hEnd W S b hStage hWeight hSel hU hO hT f
    (transfer_on_ends hQ W stage.val p b K v δ z axes F aL hWeight stage.property S
      hStage hWeight.1.1.1 hδ₁ hC hZ hComp f)

end JainFirst.Unconditional.SelectedEdgeReplacement
