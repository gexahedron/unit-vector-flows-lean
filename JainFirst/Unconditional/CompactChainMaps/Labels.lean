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

import all JainFirst.NativeInterface.V2.Application
import all JainFirst.Pairwise.NativeGraphStrips
import all JainFirst.Pairwise.NativeCylindricalOriginalEndSplitData
import all JainFirst.Pairwise.NativeCylindricalEndsSpectral
import Mathlib.Tactic.FinCases

/-! Use the coefficient of the selected trace end on the literal analytic labels of each row. -/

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

open CategoryTheory

def trace_index (j : Fin 3) : Finset E × Bool :=
  endIndex edge stage.val (![2,0,1] j)

theorem row_labels (j : Fin 3) :
    (Rows j).lower = Low ∧
    (Rows j).upper = nativeTraceEndUpperSupport hR small edge (trace_index edge stage j) := by
  fin_cases j
  · exact ⟨rfl,compactPhysicalUpperSupport_eq hR small edge (endIndex edge stage.val 2)⟩
  · exact ⟨rfl,compactPhysicalUpperSupport_eq hR small edge (endIndex edge stage.val 0)⟩
  · exact ⟨rfl,rfl⟩

variable {k : Type} [Field k]
local notation "Target" => (Dart E → UnitSphere)
local notation "Cl" L:max H:max => ↥(PolygonClass (TopCat.of Target) (stripLabels L H))

def coefficient (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (edge : E) {r : ℝ} (hR : 0 < r) (hSmall : r < 1 / 8) (i : Finset E × Bool) (f : E → kˣ)
    {L₀ L₁ : Set Target}
    (hl : L₀ = G.vertexConstraint) (hh : L₁ = nativeTraceEndUpperSupport hR hSmall edge i)
    (B : Cl L₀ L₁) : k := by
  subst L₀
  exact (compactPhysicalClassWeight G φ hR hSmall edge i f hh B).val

theorem coefficient_add {r : ℝ} (hR : 0 < r) (hSmall : r < 1 / 8) (i : Finset E × Bool) (f : E → kˣ)
    {L₀ L₁ : Set Target}
    (hl : L₀ = G.vertexConstraint) (hh : L₁ = nativeTraceEndUpperSupport hR hSmall edge i)
    (A B : Cl L₀ L₁) :
    coefficient G φ edge hR hSmall i f hl hh (A + B) =
      coefficient G φ edge hR hSmall i f hl hh A *
      coefficient G φ edge hR hSmall i f hl hh B := by
  subst L₀
  exact compactPhysicalClassWeight_add G φ hR hSmall edge i f hh A B

local notation "hLab" => row_labels G φ edge hQ p P₀ stage RU IU RO IO IW RW
  bu bu' bo bo' bt bt' c

def row_coefficient (j : Fin 3) (f : E → kˣ) : Cl (Rows j).lower (Rows j).upper → k :=
  coefficient G φ edge hR small (trace_index edge stage j) f (hLab j).1 (hLab j).2


end JainFirst.Unconditional.CompactChainMaps
