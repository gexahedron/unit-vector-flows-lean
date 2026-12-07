module

public import JainFirst.Pairwise.NativeOrdinaryCoherentCollar
public import JainFirst.Unconditional.StageCoherentCorrections.General
public import JainFirst.Pairwise.NativeOrdinaryCoherentContinuityFamily
public import JainFirst.Pairwise.NativeOrdinaryCoherentIndexCarrier
public import JainFirst.Pairwise.NativeOrdinaryCoherentInjectivityFamily

/-!
# Actual ordinary collars from the original coherent producer

The coherent producer now exposes its literal `toGeneral` projection,
continuity in the original retained gauges, and inverse range in the same
two physical slices. These fields discharge the native continuity and
neck-injectivity prerequisites for that very correction family.

The original packet and its initially retained local relative-chain index
property give index two on the complete original carrier, including the
base stage and its unchanged normalized product choice. The punctured
collar assembler then has no supplied continuity, injectivity, class,
energy, openness, nonstationarity or recovered-index conclusion.

The construction holds at the fixed original `P`, `F`, `aL` and `δ`. The
local relative-chain property and base-cap inequality are retained outputs
of the initial selector; they are not asserted at an arbitrary previously
chosen weight. The final existence theorem selects source identifications,
physical slices and one coherent family at that fixed datum exactly once.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeOrdinaryCoherentCollar

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Recovery
open JainFirst.Unconditional.StageGluing.BaseCorrection
open JainFirst.Unconditional.StageGluing.Frames
open JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
open JainFirst.Unconditional.StageCoherentCorrections
open JainFirst.Pairwise.TrineAmbient NativeBaseStage NativeBaseStageRetained
open JainFirst.Pairwise.NativeBaseStageRelativeEnergyMaslov
open JainFirst.Pairwise.NativeCoherentGluingLocalFullness
open JainFirst.Pairwise.NativeOrdinaryTwistedSpliceSource
open JainFirst.Pairwise.NativeOrdinaryPhysicalPhaseSlices

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local instance ordinarySelectedCollarExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance ordinarySelectedCollarManifold :
    IsManifold (sphereProductModel (Dart E)) ∞ (Dart E → UnitSphere) := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : Dart E, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi
    (I := fun _ : Dart E ↦ 𝓡 2) (M := fun _ : Dart E ↦ UnitSphere)

variable {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
  {δ : ℝ} {hw : StageWeight G φ P δ}

/-- The native recovery used by the collars is literally that of the
original coherent producer's unchanged family field. -/
theorem coherent_toGeneral_nativeStrip
    {S : AllStageTwistedSourceThreshold G φ hw}
    {A : AllStagePhysicalPhaseSlices G φ hw S}
    (K : StageCoherentCorrectionFamily S A)
    (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : K.toGeneral.threshold ≤ R) :
    K.toGeneral.nativeStrip b R hR = K.family.nativeStrip b R hR := rfl

/-- Attach collars to the exact already selected coherent ordinary
family. Each geometric prerequisite is derived from its literal original
projection and the original retained packet/weight/base-product data. -/
theorem exists_collarFamily_of_coherent
    {rate cap : ℝ}
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    (Qbase : ∀ (i o : mixedStageChord G (P.data ∅) ∅)
      (u : Strip (P.data ∅) i o), RetainedBaseProductChoice G φ F aL P δ i o u)
    (hRegular : AllStripsRegular G φ P hw)
    {S : AllStageTwistedSourceThreshold G φ hw}
    {A : AllStagePhysicalPhaseSlices G φ hw S}
    (K : StageCoherentCorrectionFamily S A) :
    Nonempty (CollarFamily K.toGeneral) := by
  apply exists_collarFamily hPacket hCap hδcap Qbase K.toGeneral hRegular
  · intro b
    apply NativeOrdinaryCoherentContinuity.continuous_stageNativeStrip_map_on_ray
      φ K.toGeneral b le_rfl
    apply NativeOrdinaryCoherentContinuity.locallyContinuousPairCoordinates_of_continuous
      φ (retainedFrames G φ hw b.left.val b.right.val)
      (retainedFrames_neckContinuous G φ hw b.left.val b.right.val) (K.toGeneral.toPair b) le_rfl
    exact K.continuous_pairSourceCoordinates b le_rfl
  · obtain ⟨T, hT, hn, hInj⟩ :=
      K.toGeneral.exists_recoveredQuotient_neck_injective_of_originalLocalPacket
        hPacket hRegular S A K.start_le_toGeneral_threshold K.range_inverse_le_slice
    refine ⟨T, ?_⟩
    intro b R R' hR hR' nR nR' hTR hTR' hEq
    have hPoint :
        K.toGeneral.quotient b R (hT.trans hTR) (hn b R hTR) =
          K.toGeneral.quotient b R' (hT.trans hTR') (hn b R' hTR') := hEq
    exact congrArg Subtype.val (@hInj b ⟨R, hTR⟩ ⟨R', hTR'⟩ hPoint)
  · obtain ⟨N, _hN, hIndex⟩ :=
      NativeOrdinaryCoherentIndex.exists_allStageFullDerivativeIndexTwoNeck_of_originalLocalPacket
        G φ F aL P hw hPacket hRelative hRegular Qbase K.toGeneral
    filter_upwards [eventually_ge_atTop N] with R hR b _hCR
    exact hIndex b R hR

/-- Construct the one coherent family and its punctured collars at the
already retained original ordinary-stage datum. The input base product,
weight, packet and local relative-chain index property remain fixed;
source identifications and physical slices are selected only once. -/
theorem exists_coherentCollars_on_originalStageFamily
    {rate cap : ℝ}
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRelative : LocalRelativeChainEnergyIndexAt (F.data aL) δ)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    (Qbase : ∀ (i o : mixedStageChord G (P.data ∅) ∅)
      (u : Strip (P.data ∅) i o), RetainedBaseProductChoice G φ F aL P δ i o u)
    (hRegular : AllStripsRegular G φ P hw) :
    ∃ (S : AllStageTwistedSourceThreshold G φ hw)
      (A : AllStagePhysicalPhaseSlices G φ hw S)
      (K : StageCoherentCorrectionFamily S A), Nonempty (CollarFamily K.toGeneral) := by
  obtain ⟨S, A, ⟨K⟩⟩ :=
    exists_slices_stageCoherentCorrectionFamily hPacket hRegular hCap hδcap
  exact ⟨S, A, K, exists_collarFamily_of_coherent hPacket hRelative hCap hδcap Qbase hRegular K⟩

end JainFirst.Pairwise.NativeOrdinaryCoherentCollar
