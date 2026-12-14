module

public import JainFirst.Unconditional.FirstTorusOrder.Selected
public import JainFirst.Pairwise.NearbyTransverseHeight
public import JainFirst.Pairwise.TrineHeightData
public import JainFirst.Unconditional.CylindricalEndData.Selection.CommonTorusEnd
public import JainFirst.Pairwise.NativeCylindricalIndexTwoBoundarySelectedGraphCompact
public import JainFirst.Unconditional.StageRegularity.Main.AllStrips
public import JainFirst.Unconditional.SelectedWeight.Main
public import JainFirst.Unconditional.SelectedGraphIntersection.Prepare
public import JainFirst.Unconditional.SelectedBaseZero.Split
public import JainFirst.Unconditional.SelectedBaseWitness.Kernel
public import JainFirst.Unconditional.SelectedTerminalWitness.Paper
public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness
import all JainFirst.Pairwise.NativeGraphStrips

/-! A terminal vector on the original ordinary family forces a point of the graph intersection. -/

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
    {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]

local notation "𝒪" => orders G φ
local notation "Idx" => Option (V × Bool)

variable (W : NativeCylindricalTestWindow hR) (axes : Option (V × Bool) → Dart E → Vec3)
    {ε η : ℝ}


open SelectedBaseWitness SelectedBaseZero SelectedVertexQuadratic SelectedVertexDiagonal
  SelectedTerminalWitness SelectedEdgeReplacement
  JainFirst.Pairwise.GenericCirculation JainFirst.Pairwise.VertexQuadratic

variable {F : TrineKleinHilbertHeightFamily ε} {aL : HilbertParameters}
    {rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}

local instance : SimplyConnectedSpace (Dart E → UnitSphere) :=
  GraphCoefficients.NativeStageArea.compactStageAmbient_simplyConnected (E := E)

variable (hb : G.Bridgeless)

local notation "f" => circulation G hb

theorem hits (hp : OriginalLocalPacket ε hε hπ rate δ F aL)
    (P : OrdinaryStageFamily G φ (axes none) F aL)
    (hw : StageWeight G φ P δ) (hg : AllStripsRegular G φ P hw)
    (h₁ : δ < 1)
    (he : ∀ e, ChosenEdge G φ e W axes F aL δ η)
    (h₀ : ZeroBase G hb φ P) :
    (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty := by
  have step (e : E) : DropAt G φ e P f := by
    obtain ⟨_,_,_,p,_,_,ordersChosen⟩ := he e
    obtain ⟨hQ,hEnd,hWeight,S,b,hReg,hSigned⟩ := ordersChosen none
    exact drop_at G φ e hQ p P hp hw hg hEnd W S b hReg hWeight hSigned f h₁
  obtain ⟨fx,fo,h⟩ := terminal_witness G φ P hp hw hg hb (base_failure G hb φ P h₀) step
  by_contra hn
  let _ := isEmpty_chords_final P hn
  obtain ⟨x,_,hout⟩ := h
  exact hout 0 (Subsingleton.elim _ _)

variable [rigid : ∀ i o : HamiltonianChord (F.data aL)
      (NativeTorusWeights.nativeLabels false) (NativeTorusWeights.nativeLabels true),
      Fintype (IsolatedStrip i o)]

include hb in
theorem with_polynomial (e : E)
    (hp : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hs : Simultaneous G φ η) (ht : Tiny G φ η ε) (h₁ : δ < 1)
    (hP : Ordinary G φ axes F aL δ) (he : ∀ e, ChosenEdge G φ e W axes F aL δ η)
    (hSix : ∃ c d : Fin 3 → ZMod 2, ∀ x : Fin 3 → (Coeff E)ˣ,
      diagonal F aL x = sixTerms c d (x 0 : Coeff E) (x 1) (x 2)) :
    (G.vertexConstraint ∩ Graph.edgeConstraint E).Nonempty := by
  obtain ⟨P,hP⟩ := hP
  obtain ⟨hw,hreg⟩ := hP none
  have hi := invariance G φ e W axes hp hs ht ⟨P,hP⟩ (he e) f
  have hn := numerator G hb φ F aL hSix hi
  have hv := diagonal_zero G hb φ F aL hp hn
  refine hits G φ W axes hb hp (P none) hw hreg h₁ he ?_
  intro fo
  exact base_zero G hb φ (P none) hp hv

end JainFirst.Unconditional.SelectedGraphIntersection
