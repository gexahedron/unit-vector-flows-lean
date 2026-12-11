module

public import JainFirst.Pairwise.NativeSelectedContinuationRegularityCompactCases
public import JainFirst.Pairwise.NativeSelectedContinuationInitialReadoutResidual
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactCases
public import JainFirst.Pairwise.NativeSelectedContinuationFredholmCompactWeightProjection
public import JainFirst.Unconditional.ContinuationEndJets.CompactContinuation
public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness
import all JainFirst.Floer.V4.PairExistence.GraphLagrangians
import all JainFirst.Unconditional.ContinuationWeight.FinalFrameSpectral

/-!
# Original compact physical and final fixed-brane cases

UNCOMPILED research source. Outside production and contribution manifests.
The physical case retains its genuine Hamiltonian and original branes. The
final case retains the actual moved lower brane, its Lagrangian embedding,
full endpoint paths and literal final Hamiltonian. Both use the shared
initial named-chart constructor before property-preserving Sard.

This is an INITIAL stronger selection. It does not enrich a parameter or
weak witness already fixed by a weaker existence theorem. No parameter
choice is performed by these individual residual-family suppliers.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedContinuationRegularity

open JainFirst.Pairwise.NativeSelectedContinuationReadoutDraft

open Floer Floer.V4 Analysis NativeInterface NativeInterface.V2 Unconditional.ContinuationData
open Unconditional.ContinuationEndJets Unconditional.ContinuationWeight Unconditional.OrdinaryStage
open GraphTrace NativeCylindricalOriginalEnds

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8000000

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "σ" => sphereProductForm D
local notation "I" => sphereProductModel D
local notation "Vertex" => graphBranes G φ Floer.V2.Label.vertex
local notation "VertexModel" => ModelWithCorners.pi (fun _ : V ↦ 𝓘(ℝ, Fin 3 → ℝ))
local notation "hσ" => sphereProductForm_isSymplectic D

local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Aambient" => D → Vec3
local notation "Point" => ℝ × ℝ
local notation "Feature" => ℝ × CobordismFixedBoundaryFeatures Fibre Aambient
local notation "Jet" => Feature × (Point →L[ℝ] Feature)
local notation "incl" => cobordismFixedBoundary_sphereProductInclusion D

local instance NativeSelectedContinuationRegularityReadoutCompactCasesFeatureFinite : FiniteDimensional ℝ Feature := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Aambient) := ContinuousLinearMap.finiteDimensional
  infer_instance

set_option synthInstance.maxHeartbeats 160000 in
local instance compactCaseRegularJetProperWithReadout : ProperSpace Jet := by
  let _ : FiniteDimensional ℝ (Fibre →L[ℝ] Aambient) := ContinuousLinearMap.finiteDimensional
  let _ : FiniteDimensional ℝ Feature := inferInstance
  let _ : FiniteDimensional ℝ (Point →L[ℝ] Feature) := ContinuousLinearMap.finiteDimensional
  exact FiniteDimensional.proper ℝ Jet

variable (edge : E) {R : ℝ} (hR : 0 < R) (hsmall : R < 1 / 8) (i : Finset E × Bool)
local notation "TraceEnd" => nativeTraceEndStageBrane hR hsmall edge i

/-- Exact compact physical Hamiltonian picture, allowing distinct original
collar data and keeping both genuine chords of the same original pair. -/
theorem residual_compactTraceEndPhysical_regular_withReadoutGeometry
    {Pminus Pplus : StripData σ} (K : CompactContinuationFamily Pminus Pplus)
    {input : HamiltonianChord Pplus G.vertexConstraint (TraceEnd).support}
    {output : HamiltonianChord Pminus G.vertexConstraint (TraceEnd).support}
    {δ gPlus gMinus : ℝ} (hWeightPlus : AdmissibleWeight δ gPlus) (hWeightMinus : AdmissibleWeight δ gMinus)
    (hSPlus : EndSpectralRealization Pplus Vertex TraceEnd (chordFlow Pplus 0) input gPlus)
    (hSMinus : EndSpectralRealization Pminus Vertex TraceEnd (chordFlow Pminus 0) output gMinus)
    (hAllEnd : ∀ b (u : ContinuationStrip (K.family.data b) (fun _ ↦ G.vertexConstraint)
      (fun _ ↦ (TraceEnd).support) input.val output.val), ContinuationStripFullEndJets u δ) :
    ∀ᶠ b in residual HilbertParameters,
      ∀ u : ContinuationStrip (K.family.data b) (fun _ ↦ G.vertexConstraint)
        (fun _ ↦ (TraceEnd).support) input.val output.val,
        NativeRegularAtWithChart (Z := Jet) K.family δ (fun _ ↦ G.vertexConstraint)
          (fun _ ↦ (TraceEnd).support) (fun _ ↦ Vertex) (fun _ ↦ TraceEnd)
          input.val output.val
            (fun C ↦ Nonempty (ChartReadoutGeometry incl C)) (b,u.map) := by
  let _ : (Vertex).model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : IsManifold (Vertex).model ∞ (Vertex).carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (TraceEnd).model.Boundaryless := inferInstanceAs (nativeStageModel i.1).Boundaryless
  let _ : IsManifold (TraceEnd).model ∞ (TraceEnd).carrier :=
    (nativeTraceEndStageBrane_valid hR hsmall edge i).1
  exact residual_braneCompactContinuation_regular_withReadoutGeometry Vertex TraceEnd
    (Floer.V4.graphBranes_valid G φ _).2.1 (nativeTraceEndStageBrane_valid hR hsmall edge i).2.1
    K.family (graphBranes_support G φ Floer.V2.Label.vertex) rfl input output
      hWeightPlus hWeightMinus hSPlus hSMinus hAllEnd

/-- The actual final-time fixed pair, not the physical lower brane reused as
an abstract proxy. Both spectral statements retain their literal full paths. -/
theorem residual_compactTraceEndFinal_regular_withReadoutGeometry
    (A : StripData σ) {Pminus Pplus : StripData σ}
    (K : CompactContinuationFamily Pminus Pplus)
    {input : HamiltonianChord Pplus (chordFinalLower A G.vertexConstraint) (TraceEnd).support}
    {output : HamiltonianChord Pminus (chordFinalLower A G.vertexConstraint) (TraceEnd).support}
    {δ gPlus gMinus : ℝ} (hWeightPlus : AdmissibleWeight δ gPlus) (hWeightMinus : AdmissibleWeight δ gMinus)
    (hSPlus : EndSpectralRealization Pplus (chordFinalLowerBrane A Vertex) TraceEnd (chordFlow Pplus 0) input gPlus)
    (hSMinus : EndSpectralRealization Pminus (chordFinalLowerBrane A Vertex) TraceEnd (chordFlow Pminus 0) output gMinus)
    (hAllEnd : ∀ b (u : ContinuationStrip (K.family.data b) (fun _ ↦ chordFinalLower A G.vertexConstraint)
      (fun _ ↦ (TraceEnd).support) input.val output.val), ContinuationStripFullEndJets u δ) :
    ∀ᶠ b in residual HilbertParameters,
      ∀ u : ContinuationStrip (K.family.data b) (fun _ ↦ chordFinalLower A G.vertexConstraint)
        (fun _ ↦ (TraceEnd).support) input.val output.val,
        NativeRegularAtWithChart (Z := Jet) K.family δ (fun _ ↦ chordFinalLower A G.vertexConstraint)
          (fun _ ↦ (TraceEnd).support) (fun _ ↦ chordFinalLowerBrane A Vertex) (fun _ ↦ TraceEnd)
          input.val output.val
            (fun C ↦ Nonempty (ChartReadoutGeometry incl C)) (b,u.map) := by
  let Low := chordFinalLowerBrane A Vertex
  let _ : Low.model.Boundaryless := inferInstanceAs (VertexModel).Boundaryless
  let _ : IsManifold Low.model ∞ Low.carrier := (Floer.V4.graphBranes_valid G φ _).1
  let _ : (TraceEnd).model.Boundaryless := inferInstanceAs (nativeStageModel i.1).Boundaryless
  let _ : IsManifold (TraceEnd).model ∞ (TraceEnd).carrier :=
    (nativeTraceEndStageBrane_valid hR hsmall edge i).1
  have hLow : (hσ).isNondegenerate.IsLagrangianEmbedding Low.model Low.embedding :=
    chordFlowForward_lagrangianEmbedding A (hσ) (Floer.V4.graphBranes_valid G φ _).2.1
  have hLowSupport : Low.support = chordFinalLower A G.vertexConstraint := by
    rw [chordFinalLowerBrane_support, graphBranes_support G φ Floer.V2.Label.vertex]
    rfl
  exact residual_braneCompactContinuation_regular_withReadoutGeometry Low TraceEnd hLow
    (nativeTraceEndStageBrane_valid hR hsmall edge i).2.1 K.family hLowSupport rfl input output
    hWeightPlus hWeightMinus hSPlus hSMinus hAllEnd


end JainFirst.Pairwise.NativeSelectedContinuationRegularity
