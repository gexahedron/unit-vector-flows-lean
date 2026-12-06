module

public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseBaseProduct
public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInversePhysicalCore
public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseFactorKernel
public import JainFirst.Unconditional.StageGluing.BaseCorrection.Onto.Base
public import TauCeti.Analysis.Fredholm.LevelSet.Basic

/-! The kernel upper rank of the actual retained empty-stage exterior
operator at the original weight. Only the single moving original
vertex factor can carry a kernel vector. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

open Floer Floer.V4 NativeInterface.V2 Analysis Native.StripAnalysis
open OrdinaryStageBase NativeBaseStage
open Unconditional.OrdinaryStage Unconditional.SelectedSection
open Unconditional.StageGluing.BaseCorrection
open Unconditional.StageGluing.BaseCorrection.Onto
open Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4200000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "H" => (P.data ∅)
local notation "ι" => sphereProductInclusion (Dart E)
local notation "Chord" => mixedStageChord G H (∅ : Finset E)

/-- On the exact retained base section the weighted kernel lies in
one physical moving direction. Both the comparison and its inverse
trace readout are proved for original data and chords at the given
weight; the published exterior section is not replaced. -/
theorem baseExterior_ker_finrank_le_one
    {rate δ : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    {i o : Chord} (u : Strip H i o) (hu : u.Nonstationary)
    (hIso : IsOpen (Set.singleton (stripPoint H i o ⟨u,hu⟩) : Set (StripModuli i o)))
    (b : Dart E → Vec3) (hH : (P.data ∅).hamiltonian = (mixedStageRoundData b).hamiltonian)
    (C : CompletedPhysicalSection G φ b u δ) :
    Module.finrank ℝ C.linearization.ker ≤ 1 := by
  classical
  obtain ⟨Q⟩ := nonempty_baseIsolatedProductModel G φ F aL P hPacket u hu hIso
  let planes := fun v ↦ (Q.c v).planes
  let src := baseStripNormalizedSource G φ Q.radius Q.radius_pos δ planes 4
  let x := src.symm Q.b
  let c := baseProductSectionChartOnDatum G φ δ (fun _ : V ↦ F.data aL)
    (fun v ↦ localBaseChord G φ F aL P v i) (fun v ↦ localBaseChord G φ F aL P v o)
    Q.c Q.radius Q.radius_pos H i o
  let L := fun v ↦ fderiv ℝ (Q.c v).sectionMap (Q.b v)
  have hc : c.SectionRealized H i o (graphBranes G φ Floer.V2.Label.vertex) (nativeStageBrane ∅) :=
    Q.realized
  have hx : x ∈ c.core := Q.centreCore
  have hmap : c.map x = u.map := Q.centreMap
  have hSrc : src x = Q.b := ContinuousLinearEquiv.apply_symm_apply _ _
  have hD : HasFDerivAt c.sectionMap
      (baseStripNormalizedDerivative G φ Q.radius Q.radius_pos δ planes 4 L) x := by
    change HasFDerivAt
      (baseStripNormalizedSection G φ Q.radius Q.radius_pos δ planes 4 fun v ↦ (Q.c v).sectionMap)
      (baseStripNormalizedDerivative G φ Q.radius Q.radius_pos δ planes 4 L) x
    apply baseStripNormalizedSection_hasFDerivAt
    intro v
    change HasFDerivAt (Q.c v).sectionMap (L v) (src x v)
    rw [hSrc]
    exact Q.fieldDerivative v
  let J := roundSpatialAmbientStructure (Dart E) (P.data ∅).complexStructure
  let X := fun p : ℝ × (Dart E → Vec3) ↦ spatialAmbientHeightField (Dart E) b p.2
  have hD₀ : fderiv ℝ C.chart.sectionMap 0 = C.linearization := C.hasFDerivAt.fderiv
  let core := {k : StripW1p δ C.planes 4 | k.val ∈ stripCore δ C.planes 4}
  have hδ : 0 < δ := C.realized.2.2.2.1
  have hO3 := @spatialTubeRealTube
  unfold SpatialTubeRealTube at hO3
  obtain ⟨R₂,-,-,-,hId⟩ := hO3 H i o C.tube C.background C.domain C.domain_open
    (mixedStageCompatibleCoreSpatialPrincipal G φ b (MixedStageCompatibleCoreMap.ofStrip G u)
      (P.data ∅).complexStructure)
    (mixedStageCompatibleCoreSpatialZerothResidual G φ b (MixedStageCompatibleCoreMap.ofStrip G u)
      (P.data ∅).complexStructure)
    C.principal_smooth C.residual_smooth
  obtain ⟨B,hB,hCore⟩ := exists_reverse_physicalCore_derivative_value H ι
    (sphereProductInclusion_contMDiff (Dart E)) (norm_mvfderiv_sphereProductInclusion (Dart E))
    J (roundSpatialAmbientStructure_apply_inclusion (Dart E) (P.data ∅).complexStructure)
    (contDiffAt_roundSpatialAmbientStructure_inclusion (P.data ∅).complexStructure)
    X (spatialAmbientHeightField_baseHamiltonian G φ P b hH)
    (fun _ _ ↦ ((spatialAmbientHeightField (Dart E) b).contDiff.comp contDiff_snd).contDiffAt)
    (graphBranes G φ Floer.V2.Label.vertex) (nativeStageBrane ∅)
    u c hc x hx hmap
    (baseNormalizedPlanes_hasSmoothTraceSpans G φ Q.radius Q.radius_pos planes Q.smoothSpans)
    C.chart C.realized C.chart_centre.1 C.chart_centre.2.1 R₂
    (hId ι (sphereProductInclusion_contMDiff (Dart E)))
  rw [hD.fderiv,hD₀] at hCore
  obtain ⟨f,hf⟩ := exists_originalBaseKernelInjection_to_movingFactor G φ Q.radius Q.radius_pos
    hδ.le planes C.planes C.linearization L Q.moving Q.movingFredholm Q.movingOnto Q.inactive
    B hB core (Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (topologicalClosure_span_stripCore_preimage δ C.planes 4)) hCore
  let : FiniteDimensional ℝ (L Q.moving).ker := Q.movingFredholm.finite_ker
  have hn : Module.finrank ℝ (L Q.moving).ker = 1 :=
    (ContinuousLinearMap.finrank_ker_eq_iff_index_eq _ Q.movingOnto).2 Q.movingIndex
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans_eq hn

end JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse

/-- info: 'JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.baseExterior_ker_finrank_le_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse.baseExterior_ker_finrank_le_one
