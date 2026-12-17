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
public import JainFirst.Validation.OriginalCompactIndexedPrimaryThenRelative
public import JainFirst.Unconditional.ContinuationData.CompactPairs
import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral
import Mathlib.Tactic.FinCases

/-! Choose the six primary members and the three based parameters at the given endpoints. -/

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
    (stage : {s : Finset E // edge ∉ s})
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y₀" => nativeTraceEndStageBrane hR small edge (endIndex edge stage.val 0)
local notation "Y₂" => nativeTraceEndStageBrane hR small edge (endIndex edge stage.val 2)
local notation "Vertex" => graphBranes G φ JainFirst.Floer.V2.Label.vertex

def Eligible (η : ℝ) : Prop :=
  stage.val = ∅ ∧
  (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x, |(P₀.data stage.val).hamiltonian (t,x)| ≤ η) ∧
  (∀ t ∈ Ioo (0 : ℝ) 1, ∀ x,
    |(Q.data p (endIndex edge stage.val 1)).hamiltonian (t,x)| ≤ η)

def Trips (δ η : ℝ) : Prop :=
  ∃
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
    (c : HilbertParameters × HilbertParameters × HilbertParameters),
    (∀ l, Initial (based_trips G φ edge hQ p P₀ stage RU IU RO IO IW RW
      0 0 0 0 0 0 0) δ ((![bu,bu',bo,bo',bt,bt'] : Fin 6 → HilbertParameters) l)) ∧
    CompactFibreRegular Vertex Y₂ RW IW bt' bt δ G.vertexConstraint (Y₂).support c.1 ∧
    CompactFibreRegular Vertex Y₀ RO IO bo bo' δ G.vertexConstraint (Y₀).support c.2.1 ∧
    CompactFibreRegular Vertex (nativeStageBrane stage.val) IU RU bu' bu δ
      G.vertexConstraint (edgeStage stage.val) c.2.2 ∧
    (Eligible G φ edge (Q := Q) p P₀ stage η →
      SmallCurvature (paper_based_trips G φ edge hQ p P₀ stage RU IU RO IO IW RW
        bu bu' bo bo' bt bt' c 2))

def Selects (η : ℝ) : Prop :=
  ∀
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
    {rate δ : ℝ} {hε : 0 < ε} {hπ : ε < Real.pi}
    (_hPacket : OriginalLocalPacket ε hε hπ rate δ F aL)
    (hw : StageWeight G φ P₀ δ) (_hReg : AllStripsRegular G φ P₀ hw)
    (_hEnd : EndTupleRegular G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
      (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q p δ)
    (W : NativeCylindricalTestWindow hR)
    (_hWeight : OriginalPacketCylindricalWeight hQ W axes F aL δ),
    Trips G φ edge hQ p P₀ stage δ η

theorem select_trips : ∃ η > 0, Selects G φ η := by
  obtain ⟨η,hη,h⟩ := exists_indexed_primary_and_paper_relative G φ
  refine ⟨η,hη,?_⟩
  intro e r hr small' b U' Q' hQ' p' ax ε' F' aL' P s rate δ hε hπ hp hw hg he W hc
  have ha : OrdinaryStageAllStagesAdmissible G φ P δ := by
    obtain ⟨_,_,_,_,_,_,_,_,_,_,hfix⟩ := hc
    exact hfix.1.2.2.1 P
  let fam := fun A B : StripData (sphereProductForm (Dart E)) ↦
    Classical.choice (exists_compactContinuationFamily A B)
  let H := h e hQ' hc.2.2.2.1 hc.2.2.2.2.1 p' he P ha hp hw hg
    (fun _ : Unit ↦ s)
    (fun _ ↦ fam (Q'.data p' (endIndex e s.val 1)) (P.data s.val))
    (fun _ ↦ fam (P.data s.val) (Q'.data p' (endIndex e s.val 1)))
    (fun _ ↦ fam (Q'.data p' (endIndex e s.val 0)) (imageDatum G φ e hr P s.val))
    (fun _ ↦ fam (imageDatum G φ e hr P s.val) (Q'.data p' (endIndex e s.val 0)))
    (fun _ ↦ fam (P.data (insert e s.val)) (Q'.data p' (endIndex e s.val 2)))
    (fun _ ↦ fam (Q'.data p' (endIndex e s.val 2)) (P.data (insert e s.val)))
    (fun _ _ ↦ 1) (fun _ _ ↦ one_pos) (ρ := 1) one_pos
  obtain ⟨u,hu,c,_,hv⟩ := H
  obtain ⟨⟨hU,hO,hT⟩,hA⟩ := hv ()
  refine ⟨fam _ _,fam _ _,fam _ _,fam _ _,fam _ _,fam _ _,u 0 (),u 1 (),u 2 (),u 3 (),
    u 4 (),u 5 (),c,?_,hU,hO,hT,hA⟩
  intro l
  fin_cases l
  · exact (hu 0 ()).2
  · exact (hu 1 ()).2
  · exact (hu 2 ()).2
  · exact (hu 3 ()).2
  · exact (hu 4 ()).2
  · exact (hu 5 ()).2

end JainFirst.Unconditional.FirstTorusOrder
