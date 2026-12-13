module

public import JainFirst.Unconditional.FixedContinuationInverse.Both
public import JainFirst.Unconditional.ContinuationChordEnds.Paper
public import JainFirst.Unconditional.ContinuationPreglueResidual.Paper
public import JainFirst.Unconditional.ContinuationActualIndex.CompactIndexSelected
public import JainFirst.Unconditional.ContinuationActualIndex.CompactIndexOrdinary
public import JainFirst.Unconditional.ContinuationActualIndex.CompactIndexEnds
public import JainFirst.Unconditional.ContinuationActualIndex.CompactIndexIncoming
public import JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
import all JainFirst.Pairwise.NativeCylindricalEndsLagrangian

/-! The uniform weight supplies the admissible end data in all eight compact cases. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.Unconditional.FixedContinuationInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
  JainFirst.Unconditional.ContinuationData JainFirst.Unconditional.OrdinaryStage
  JainFirst.Pairwise.NativeCylindricalOriginalEnds JainFirst.Pairwise.CylindricalGraphBraneAttachment
  JainFirst.Pairwise.NativeSelectedContinuationRegularity
  JainFirst.Unconditional.CylindricalEndData JainFirst.Unconditional.CylindricalEndData.Boundary
  JainFirst.Unconditional.CylindricalAlignedMembers JainFirst.Pairwise.NativeCylindricalReindex
  JainFirst.Pairwise.GraphCoefficients.NativeVertexSupport

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 11500000
set_option maxRecDepth 4096
set_option synthInstance.maxSize 2000
set_option synthInstance.maxHeartbeats 170000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {edge : E}
  {R : ℝ} {hR : 0 < R} [Fact (R < 1 / 8)]
  {a : Dart E → Vec3} {U : Set (Dart E → UnitSphere)}
  {Q : EndFamily (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) a U}
  (hQ : EndMembers G φ edge (Native.Slice.Block.productStructure_compatible (Dart E))
    (manuscriptUpper hR edge) (manuscriptUpper_compatible hR edge) hR a U Q)
  (W : NativeCylindricalTestWindow hR)

local notation "hRef" => Native.Slice.Block.productStructure_compatible (Dart E)
local notation "Up" => manuscriptUpper hR edge
local notation "hUp" => manuscriptUpper_compatible hR edge
local notation "WB" => NativeCylindricalAdmissible.bufferedWindow W
local notation "Λ" => JainFirst.Analysis.HilbertParameters
local notation "small" => Fact.out (p := R < 1 / 8)
local notation "Y" i:max => nativeTraceEndStageBrane hR small edge i
local notation "Physical" => originalHeightData hRef Up hUp a
local notation "Final" => originalFinalData hRef Up hUp a
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "hσ" => sphereProductForm_isSymplectic (Dart E)

open JainFirst.Unconditional.ContinuationWeight
  JainFirst.Unconditional.ContinuationPreglueResidual
  JainFirst.Unconditional.ContinuationChordEnds
  JainFirst.Pairwise.NativeCylindricalCommonWeightPicker
  JainFirst.Pairwise.GraphTrace
  JainFirst.Pairwise.NativeSelectedContinuationFredholm
  JainFirst.Pairwise.NativeSelectedContinuationSection
  JainFirst.Pairwise.NativeCylindricalMemberCapAssembly
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationEquationContinuity
  JainFirst.Unconditional.ContinuationPhysicalPhase

variable {ordinaryAxes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
  {aL : JainFirst.Analysis.HilbertParameters} {δ : ℝ}


theorem ready_stage (P : OrdinaryStageFamily G φ ordinaryAxes F aL) (s : Finset E)
    (hOrd : OrdinaryStageAllStagesAdmissible G φ P δ) :
    EndReady B₀ (nativeStageBrane s) G.vertexConstraint (edgeStage s) (P.data s) δ := by
  refine ⟨vertexBrane_boundaryless,stageBrane_boundaryless s,
    graphBranes_valid G φ JainFirst.Floer.V2.Label.vertex,nativeStageBrane_valid s,
    vertexBrane_support_eq,nativeStageBrane_support s,chordFiniteness G φ _ F aL P s,
    ?_,ordinary_endpointRateSupplier P s hOrd⟩
  intro g
  exact ordinaryCompactSpectra_at_retainedWeight G φ P hOrd s
    (ordinaryStage_is_base_or_height_of_chord G φ P s g) g

theorem ready_incoming (P : OrdinaryStageFamily G φ ordinaryAxes F aL) (s : Finset E)
    (hOrd : OrdinaryStageAllStagesAdmissible G φ P δ) :
    EndReady B₀ (Y (s,false)) G.vertexConstraint (Y (s,false)).support (P.data s) δ := by
  rw [nativeTraceEndStageBrane_false_eq_nativeStageBrane edge hR small s,nativeStageBrane_support]
  exact ready_stage P s hOrd

include hQ in
theorem ready_physical (i : Finset E × Bool)
    (hc : CylindricalCompactEndsAdmissible G φ edge hRef Up hUp hR a δ) :
    EndReady B₀ (Y i) G.vertexConstraint (Y i).support (Physical i) δ := by
  refine ⟨vertexBrane_boundaryless,traceBrane_boundaryless i,
    graphBranes_valid G φ JainFirst.Floer.V2.Label.vertex,nativeTraceEndStageBrane_valid hR small edge i,
    vertexBrane_support_eq,rfl,
    retainedCompactPhysical_chords_finite G φ edge hRef Up hUp hR a i hQ,
    ?_,physical_endpointRateSupplier i hc⟩
  intro g
  obtain ⟨gap,h,hg,_⟩ := (hc.2 i).2.2.1 g
  exact ⟨gap,h,hg⟩

include hQ in
theorem ready_selected (p : Λ) (i : Finset E × Bool)
    (hs : CompactMemberSpectralWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ)
    (hr : CompactMemberRateWeight (G := G) (φ := φ) (edge := edge) (hR := hR) Q δ) :
    EndReady B₀ (Y i) G.vertexConstraint (Y i).support (Q.data p i) δ := by
  refine ⟨vertexBrane_boundaryless,traceBrane_boundaryless i,
    graphBranes_valid G φ JainFirst.Floer.V2.Label.vertex,nativeTraceEndStageBrane_valid hR small edge i,
    vertexBrane_support_eq,rfl,selectedCompact_chords_finite G φ edge hQ p i,
    ?_,selectedCompact_endpointRateSupplier p i hr⟩
  intro g
  obtain ⟨gap,h⟩ := hs p
  exact ⟨gap i g,(h i g).1,(h i g).2.1⟩

include hQ in
theorem ready_final (i : Finset E × Bool)
    (hc : CylindricalCompactEndsAdmissible G φ edge hRef Up hUp hR a δ) :
    EndReady (chordFinalLowerBrane (Physical i) B₀) (Y i)
      (chordFinalLower (Physical i) G.vertexConstraint) (Y i).support (Final i) δ := by
  let A := Physical i
  let L := chordFinalLowerBrane A B₀
  let _ : Finite (HamiltonianChord A G.vertexConstraint (Y i).support) :=
    retainedCompactPhysical_chords_finite G φ edge hRef Up hUp hR a i hQ
  have he : L.support = chordFinalLower A G.vertexConstraint := by
    rw [chordFinalLowerBrane_support, graphBranes_support G φ JainFirst.Floer.V2.Label.vertex]
    rfl
  have hv : L.Valid (hσ).isNondegenerate := by
    have hf : Continuous (chordFlow A 0 1) :=
      ((chordFlow_contMDiff A (hσ).isNondegenerate).comp
        ((contMDiff_const (c := ((0 : ℝ), (1 : ℝ)))).prodMk contMDiff_id)).continuous
    refine ⟨(graphBranes_valid G φ JainFirst.Floer.V2.Label.vertex).1,
      chordFlowForward_lagrangianEmbedding A (hσ)
        (graphBranes_valid G φ JainFirst.Floer.V2.Label.vertex).2.1,?_⟩
    rw [chordFinalLowerBrane_support]
    exact (graphBranes_valid G φ JainFirst.Floer.V2.Label.vertex).2.2.image hf
  exact ⟨vertexBrane_boundaryless (G := G) (φ := φ),traceBrane_boundaryless i,
    hv,nativeTraceEndStageBrane_valid hR small edge i,he,rfl,
    Finite.of_equiv _ (chordFinalFrameChordEquiv A (hσ)),
    retainedCompactCylindricalFinalSpectra G φ edge hRef Up hUp hR a i hc,
    final_endpointRateSupplier i hc⟩

end JainFirst.Unconditional.FixedContinuationInverse
