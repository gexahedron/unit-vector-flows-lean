module

public import JainFirst.Unconditional.NativeInteriorCharts.BaseRankUpper
public import JainFirst.Unconditional.NativeInteriorCharts.BaseForwardPhysicalCore
public import JainFirst.Pairwise.NativeBaseStageOriginalPacketQuotient
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Pairwise.OrdinaryStageBaseTubularChart

/-! Equality of the full weighted index in the originally retained product
coordinates and in the centered completed physical quotient coordinates. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.NativeInteriorCharts

open JainFirst.Pairwise
open Floer Floer.V4 NativeInterface.V2 TrineAmbient
open JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverse
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.PSS
open JainFirst.Unconditional.SelectedSection JainFirst.Native.StripAnalysis
open JainFirst.Unconditional.StageGluing.BaseCorrection
open JainFirst.Unconditional.StageGluing.BaseCorrection.Onto
open JainFirst.Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 8800000
set_option synthInstance.maxHeartbeats 300000

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε rate δ : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL)

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "H" => P.data ∅
local notation "Chord" => HamiltonianChord H G.vertexConstraint (edgeStage (∅ : Finset E))

/-- Both actual full indices agree, at the original weight and full chords.
No nonisolation or index restriction is used in the transport. -/
theorem baseExterior_full_index_eq_retained_product
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    {i o : Chord} (u : Strip H i o)
    (Q : RetainedBaseProductChoice G φ F aL P δ i o u)
    (axes' : Dart E → Vec3) (hH : (P.data ∅).hamiltonian = (mixedStageRoundData axes').hamiltonian)
    (C : CompletedPhysicalSection G φ axes' u δ)
    (hFred : C.linearization.IsFredholm) (hOnto : Surjective C.linearization) :
    C.linearization.index = (fderiv ℝ Q.chart.sectionMap Q.center).index := by
  obtain ⟨_,hAcc,_⟩ :=
    originalLocalPacket_nativeFields ε P.local_pos P.local_lt_pi rate δ F aL hPacket
  have hδ : 0 < δ := hAcc.2.1
  let inclusion := sphereProductInclusion (Dart E)
  let J := roundSpatialAmbientStructure (Dart E) (P.data ∅).complexStructure
  let X := fun p : ℝ × (Dart E → Vec3) ↦ spatialAmbientHeightField (Dart E) axes' p.2
  have hD₀ : fderiv ℝ C.chart.sectionMap 0 = C.linearization := C.hasFDerivAt.fderiv
  let core := {k : StripW1p δ Q.chart.planes 4 | k.val ∈ stripCore δ Q.chart.planes 4}
  have hO3 := @spatialTubeRealTube
  unfold SpatialTubeRealTube at hO3
  obtain ⟨R₂,-,-,-,hId⟩ := hO3 H i o C.tube C.background C.domain C.domain_open
    (mixedStageCompatibleCoreSpatialPrincipal G φ axes' (MixedStageCompatibleCoreMap.ofStrip G u)
      (P.data ∅).complexStructure)
    (mixedStageCompatibleCoreSpatialZerothResidual G φ axes' (MixedStageCompatibleCoreMap.ofStrip G u)
      (P.data ∅).complexStructure)
    C.principal_smooth C.residual_smooth
  obtain ⟨B,hB,hTransport⟩ := exists_forward_physicalCore_derivative_value H inclusion
    (sphereProductInclusion_contMDiff (Dart E)) (norm_mvfderiv_sphereProductInclusion (Dart E))
    J (roundSpatialAmbientStructure_apply_inclusion (Dart E) (P.data ∅).complexStructure)
    (contDiffAt_roundSpatialAmbientStructure_inclusion (P.data ∅).complexStructure)
    X (spatialAmbientHeightField_baseHamiltonian G φ P axes' hH)
    (fun _ _ ↦ ((spatialAmbientHeightField (Dart E) axes').contDiff.comp contDiff_snd).contDiffAt)
    (graphBranes G φ Floer.V2.Label.vertex) (nativeStageBrane ∅)
    u Q.chart Q.spec.1 Q.center Q.spec.2.1 Q.spec.2.2.1
    C.chart C.realized C.chart_centre.1 C.chart_centre.2.1 R₂
    (hId inclusion (sphereProductInclusion_contMDiff (Dart E)))
  rw [hD₀] at hTransport
  let : CompleteSpace (StripW1p δ C.planes 4) := Submodule.topologicalClosure.completeSpace _
  let : CompleteSpace (StripW1p δ Q.chart.planes 4) := Submodule.topologicalClosure.completeSpace _
  obtain ⟨f,hf⟩ := exists_kerInjection_of_dense_derivative_value_transport
    C.linearization (stripGrowingValueL δ C.planes 4) hFred hOnto
    (nativeStripWeightedValue_injective δ hδ.le _ 4)
    (fderiv ℝ Q.chart.sectionMap Q.center) (stripGrowingValueL δ Q.chart.planes 4)
    (nativeStripWeightedValue_injective δ hδ.le _ 4) B B hB core
    (Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (topologicalClosure_span_stripCore_preimage δ Q.chart.planes 4)) hTransport
  let : FiniteDimensional ℝ C.linearization.ker := hFred.finite_ker
  apply le_antisymm
  · rw [ContinuousLinearMap.index_of_surjective C.linearization hOnto]
    exact baseExterior_ker_finrank_le_retained_full_index G φ F aL P hPacket u Q axes' hH C
  · rw [ContinuousLinearMap.index_of_surjective C.linearization hOnto,
        ContinuousLinearMap.index_of_surjective _ Q.spec.2.2.2.2.2]
    exact_mod_cast LinearMap.finrank_le_finrank_of_injective hf

end JainFirst.Unconditional.NativeInteriorCharts

/-- info: 'JainFirst.Unconditional.NativeInteriorCharts.baseExterior_full_index_eq_retained_product' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.NativeInteriorCharts.baseExterior_full_index_eq_retained_product
