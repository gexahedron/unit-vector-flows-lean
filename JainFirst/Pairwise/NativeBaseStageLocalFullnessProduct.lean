module

public import JainFirst.Pairwise.NativeBaseStageLocalFullnessKernel
public import JainFirst.Pairwise.NativeOrdinaryStagePhaseSliceInverseBaseRank
public import JainFirst.Pairwise.NativeBaseStageRetainedProductNativeIndex
public import JainFirst.Pairwise.NativeBaseStageRelativeIndexAttachment
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Pairwise.OrdinaryStageBaseTubularChart
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-!
# Native base kernel bound from the exact retained product index

The original product choice `Q` is kept fixed. Its moving factor indices
are attached to actual realized spatial comparison charts by the existing
same-transport native-index theorem. The stationary comparison charts
retain the original positive weight; their zero-weight constant models
are used only to eliminate their weighted kernel readouts.

The comparison product is auxiliary. Every moving comparison index is
proved equal to its factor of `Q`, and the stationary factors of `Q`
already have index zero. Thus the finite-active kernel injection bounds
the actual `CompletedPhysicalSection` kernel by the full index of the
original retained product, without identifying two unrelated charts.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped BigOperators BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeBaseStageLocalFullness

open Floer Floer.V4 Floer.SplitProduct TrineAmbient TrineReindex
open NativeInterface.V2 GraphCoefficients OrdinaryStageBase Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripConstantPrincipal)
open NativeBaseStage NativeBaseStageRelativeIndexAttachment
open NativeOrdinaryStagePhaseSliceInverse
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.PSS
open Unconditional.SelectedSection Unconditional.StageGluing.BaseCorrection
open Unconditional.StageGluing.BaseCorrection.Onto
open Unconditional.CylindricalRegularity.Conjugacy

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local notation "Z" => TrineArcFibre

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
    (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL)

local notation "D" => (F.data aL)
local notation "H" => (P.data ∅)
local notation "Chord" => HamiltonianChord H G.vertexConstraint (edgeStage (∅ : Finset E))
local notation "localChord" v:max i:max => localBaseChord G φ F aL P v i
local notation "locals" v:max u:max => localBaseStrip G φ F aL P v u

/-- A full index of two on the exact retained base product bounds the
kernel of any actual completed physical section of that same strip by
two. No isolation assumption, replacement datum, new weight cap, or
unproved invariance of an arbitrary realized chart is used. -/
theorem baseExterior_ker_finrank_le_two_of_retained_index_two
    {rate δ : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    {i o : Chord} (u : Strip H i o)
    (Q : RetainedBaseProductChoice G φ F aL P δ i o u)
    (hIndex : (fderiv ℝ Q.chart.sectionMap Q.center).index = 2)
    (axes' : Dart E → Vec3) (hH : (P.data ∅).hamiltonian = (mixedStageRoundData axes').hamiltonian)
    (C : CompletedPhysicalSection G φ axes' u δ) :
    Module.finrank ℝ C.linearization.ker ≤ 2 := by
  classical
  obtain ⟨_,hAcc,hOff⟩ :=
    originalLocalPacket_nativeFields ε P.local_pos P.local_lt_pi rate δ F aL hPacket
  have hδ : 0 < δ := hAcc.2.1
  let active : Set V := {v | (locals v u).Nonstationary}
  let original (v : V) := fderiv ℝ (Q.localChart v).sectionMap (Q.localCenter v)
  have hOriginalFred (v : V) : (original v).IsFredholm := by
    by_cases hv : (locals v u).Nonstationary
    · exact (Q.moving_nativeIndex_of_pairAcceptance hAcc v hv).1
    · exact (Q.stationary_index_zero v hv).1
  have hOriginalIndex : (fderiv ℝ Q.chart.sectionMap Q.center).index =
      ∑ v, (original v).index := by
    let planes := fun v ↦ (Q.localChart v).planes
    let src := baseStripNormalizedSource G φ Q.radius Q.radius_pos δ planes 4
    have hsrc : src Q.center = Q.localCenter := src.apply_symm_apply _
    have hD : HasFDerivAt Q.chart.sectionMap
        (baseStripNormalizedDerivative G φ Q.radius Q.radius_pos δ planes 4 original)
        Q.center := by
      change HasFDerivAt
        (baseStripNormalizedSection G φ Q.radius Q.radius_pos δ planes 4
          (fun v ↦ (Q.localChart v).sectionMap)) _ _
      apply baseStripNormalizedSection_hasFDerivAt
      intro v
      change HasFDerivAt (Q.localChart v).sectionMap (original v) (src Q.center v)
      rw [hsrc]
      exact Q.local_hasFDerivAt v
    rw [hD.fderiv]
    exact baseStripNormalizedDerivative_index G φ Q.radius Q.radius_pos δ planes 4 original
      Q.local_onto (fun v ↦ (hOriginalFred v).finite_ker)
  have hex (v : V) :
      ∃ (c : StripSectionChart D (localChord v i) (localChord v o) 4 δ)
        (b : StripW1p δ c.planes 4),
        c.SectionRealized D _ _ (trineArcBrane false) (trineArcBrane true) ∧
          b ∈ c.core ∧ c.map b = (locals v u).map ∧
          HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap b) b ∧
          HasSmoothTraceSpans c.planes ∧
          (v ∈ active → (fderiv ℝ c.sectionMap b).IsFredholm ∧
            Surjective (fderiv ℝ c.sectionMap b) ∧
            (fderiv ℝ c.sectionMap b).index = (original v).index) ∧
          (v ∉ active → ∃ (R : Bool → Submodule ℝ Z) (J : Z →L[ℝ] Z),
            c.planes = (fun side _ ↦ R side) ∧
            HEq (fderiv ℝ c.sectionMap b)
              (stripConstantPrincipal J δ (fun side _ ↦ R side) 4) ∧
            (stripConstantPrincipal J 0 (fun side _ ↦ R side) 4).IsInvertible) := by
    by_cases hv : (locals v u).Nonstationary
    · obtain ⟨_,T,_,hNative⟩ := Q.moving_nativeIndex_of_pairAcceptance hAcc v hv
      obtain ⟨background,S,U,hU,hG,hF,hJet,hBg,hTube,hMap,_,hReal,hD,hFred,hI⟩ := hNative
      obtain ⟨off⟩ := hOff _ _ (locals v u) hv
      let c : StripSectionChart D (localChord v i) (localChord v o) 4 δ :=
        S.spatialSectionChart background U hU _ _ hG hF D (localChord v i) (localChord v o)
      have hOnto : Surjective (fderiv ℝ c.sectionMap 0) :=
        off.centered_derivative_onto T S hδ.le hTube hMap background hJet U hU hG hF hBg
      have hFred' : (fderiv ℝ c.sectionMap 0).IsFredholm := by
        rw [hD.fderiv]
        exact hFred
      have hI' : (fderiv ℝ c.sectionMap 0).index = (original v).index := by
        rw [hD.fderiv]
        exact hI
      exact ⟨c,0,hReal,S.zero_mem_core,hMap,hD.differentiableAt.hasFDerivAt,
        trineSpatialPlanes_hasSmoothTraceSpans (locals v u) T,
        fun _ ↦ ⟨hFred',hOnto,hI'⟩,fun hn ↦ False.elim (hn hv)⟩
    · obtain ⟨c,R₀,R₁,hPlanes,hReal,hCore,hMap,_,hD,hInv⟩ :=
        exists_stationary_factor_constant_model D ε P.local_pos P.local_lt_pi
          (F.height aL) (F.roundEnds aL) hδ (locals v u) hv
      have hFD : HasFDerivAt c.sectionMap (fderiv ℝ c.sectionMap 0) 0 :=
        (((sr_smooth hReal).contDiffAt
          ((sr_isOpen hReal).mem_nhds (sr_core_subset hReal hCore))).differentiableAt
          (by simp)).hasFDerivAt
      have hSpans : HasSmoothTraceSpans c.planes := by
        rw [hPlanes]
        exact constantPlanes_hasSmoothTraceSpans (fun side ↦ if side then R₁ else R₀)
      exact ⟨c,0,hReal,hCore,hMap,hFD,hSpans,fun hn ↦ False.elim (hv hn),
        fun _ ↦ ⟨fun side ↦ if side then R₁ else R₀,_,hPlanes,hD,hInv⟩⟩
  choose c b hReal hCore hMap hFD hSpans hActive hInactive using hex
  obtain ⟨r,hr,hProduct⟩ := exists_baseProductSectionChartOnDatum_realized G φ δ hδ
    (fun _ : V ↦ D) (fun v ↦ localChord v i) (fun v ↦ localChord v o)
    c hReal b hCore H P.base i o
  let planes := fun v ↦ (c v).planes
  let src := baseStripNormalizedSource G φ r hr δ planes 4
  let x := src.symm b
  let product := baseProductSectionChartOnDatum G φ δ (fun _ : V ↦ D)
    (fun v ↦ localChord v i) (fun v ↦ localChord v o) c r hr H i o
  let L := fun v ↦ fderiv ℝ (c v).sectionMap (b v)
  have hsrc : src x = b := src.apply_symm_apply _
  have hx : x ∈ product.core := by
    change src x ∈ Set.pi univ (fun v ↦ (c v).core)
    rw [hsrc]
    exact fun v _ ↦ hCore v
  have hmap : product.map x = u.map := by
    change assembleMapC (vertexDartEquiv G φ)
      (fun v ↦ piMap ((c v).map (src x v))) = u.map
    rw [hsrc]
    have hm (v : V) : (c v).map (b v) = tupleMap (blockMapC (vertexDartEquiv G φ) v u.map) :=
      (hMap v).trans (localBaseStrip_map G φ F aL P v u)
    simp_rw [hm,piMap_tupleMap]
    exact assembleMapC_block (vertexDartEquiv G φ) u.map
  have hD : HasFDerivAt product.sectionMap
      (baseStripNormalizedDerivative G φ r hr δ planes 4 L) x := by
    change HasFDerivAt
      (baseStripNormalizedSection G φ r hr δ planes 4 (fun v ↦ (c v).sectionMap)) _ _
    apply baseStripNormalizedSection_hasFDerivAt
    intro v
    change HasFDerivAt (c v).sectionMap (L v) (src x v)
    rw [hsrc]
    exact hFD v
  let inclusion := sphereProductInclusion (Dart E)
  let J := roundSpatialAmbientStructure (Dart E) (P.data ∅).complexStructure
  let X := fun p : ℝ × (Dart E → Vec3) ↦ spatialAmbientHeightField (Dart E) axes' p.2
  have hD₀ : fderiv ℝ C.chart.sectionMap 0 = C.linearization := C.hasFDerivAt.fderiv
  let core := {k : StripW1p δ C.planes 4 | k.val ∈ stripCore δ C.planes 4}
  have hO3 := @spatialTubeRealTube
  unfold SpatialTubeRealTube at hO3
  obtain ⟨R₂,-,-,-,hId⟩ := hO3 H i o C.tube C.background C.domain C.domain_open
    (mixedStageCompatibleCoreSpatialPrincipal G φ axes' (MixedStageCompatibleCoreMap.ofStrip G u)
      (P.data ∅).complexStructure)
    (mixedStageCompatibleCoreSpatialZerothResidual G φ axes' (MixedStageCompatibleCoreMap.ofStrip G u)
      (P.data ∅).complexStructure)
    C.principal_smooth C.residual_smooth
  obtain ⟨B,hB,hTransport⟩ := exists_reverse_physicalCore_derivative_value H inclusion
    (sphereProductInclusion_contMDiff (Dart E)) (norm_mvfderiv_sphereProductInclusion (Dart E))
    J (roundSpatialAmbientStructure_apply_inclusion (Dart E) (P.data ∅).complexStructure)
    (contDiffAt_roundSpatialAmbientStructure_inclusion (P.data ∅).complexStructure)
    X (spatialAmbientHeightField_baseHamiltonian G φ P axes' hH)
    (fun _ _ ↦ ((spatialAmbientHeightField (Dart E) axes').contDiff.comp contDiff_snd).contDiffAt)
    (graphBranes G φ Floer.V2.Label.vertex) (nativeStageBrane ∅)
    u product hProduct x hx hmap
    (baseNormalizedPlanes_hasSmoothTraceSpans G φ r hr planes hSpans)
    C.chart C.realized C.chart_centre.1 C.chart_centre.2.1 R₂
    (hId inclusion (sphereProductInclusion_contMDiff (Dart E)))
  rw [hD.fderiv,hD₀] at hTransport
  obtain ⟨f,hf⟩ := exists_originalBaseKernelInjection_to_activeFactors G φ r hr hδ.le
    planes C.planes C.linearization L active
    (fun v ↦ (hActive v.val v.property).1)
    (fun v ↦ (hActive v.val v.property).2.1)
    hInactive B hB core (Submodule.dense_iff_topologicalClosure_eq_top.mpr
      (topologicalClosure_span_stripCore_preimage δ C.planes 4)) hTransport
  let : ∀ v : active, FiniteDimensional ℝ (L v.val).ker :=
    fun v ↦ (hActive v.val v.property).1.finite_ker
  have hInactiveIndex (v : {v : V // v ∉ active}) : (original v.val).index = 0 :=
    (Q.stationary_index_zero v.val v.property).2
  have hActiveSum : (∑ v : active, (original v.val).index) =
      ∑ v : V, (original v).index := by
    have hsum := Fintype.sum_subtype_add_sum_subtype (fun v : V ↦ v ∈ active)
      (fun v ↦ (original v).index)
    have hzero : (∑ v : {v : V // v ∉ active}, (original v.val).index) = 0 :=
      Finset.sum_eq_zero (fun v _ ↦ hInactiveIndex v)
    rw [hzero,add_zero] at hsum
    exact hsum
  have hDim : (Module.finrank ℝ (∀ v : active, (L v.val).ker) : ℤ) = 2 := by
    rw [Module.finrank_pi_fintype]
    push_cast
    calc
      (∑ v : active, (Module.finrank ℝ (L v.val).ker : ℤ)) =
          ∑ v : active, (original v.val).index := by
        apply Finset.sum_congr rfl
        intro v _
        exact (ContinuousLinearMap.index_of_surjective (L v.val)
          (hActive v.val v.property).2.1).symm.trans (hActive v.val v.property).2.2
      _ = ∑ v : V, (original v).index := hActiveSum
      _ = 2 := hOriginalIndex.symm.trans hIndex
  have hDim' : Module.finrank ℝ (∀ v : active, (L v.val).ker) = 2 := by
    exact_mod_cast hDim
  exact (LinearMap.finrank_le_finrank_of_injective hf).trans_eq hDim'

end JainFirst.Pairwise.NativeBaseStageLocalFullness
