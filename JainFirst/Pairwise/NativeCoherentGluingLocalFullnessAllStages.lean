module

public import JainFirst.Pairwise.NativeCoherentGluingLocalFullnessStage
public import JainFirst.Pairwise.NativeCoherentGluingLocalFullnessBase
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.NativeInterface.V2.Strips

/-!
# Local fullness of the original coherent gluing map at every stage

The carrier includes the base stage and every proper stage. At a proper
stage we use the exact retained selected-section index. At the base stage
we use the index of the exact originally retained normalized product and
the original base-model cap. Its kernel comparison gives a bound for the
actual native quotient chart. Continuity and injectivity of the same neck
curve rule out an isolated quotient point, hence force native index two.

The resulting real coordinate and the intermediate value theorem prove
local fullness on the later open neck ray for the literal supplied
correction family. All weights, packets, retained product choices, full
end chords, corrections and recoveries stay fixed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCoherentGluingLocalFullness

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Recovery
open JainFirst.Unconditional.StageGluing.BaseCorrection
open JainFirst.Pairwise.TrineAmbient NativeBaseStage NativeBaseStageRetained

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v}

local notation "D" => Dart E
local notation "Pt" => D → UnitSphere

local instance allStageLocalFullnessExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance allStageLocalFullnessManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- The native strip topology is induced by its compactified map, so
the original map-continuity input passes to the exact translation quotient. -/
private theorem continuous_stageNativeQuotientRay
    {axes : D → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
    {δ : ℝ} {hw : StageWeight G φ P δ}
    (C : StageCorrectionFamily P hw) (b : AllStageBrokenConfigurations G φ P)
    (N : ℝ) (hN : C.threshold ≤ N)
    (hNon : ∀ r : Ioi N, (C.nativeStrip b r.val (hN.trans r.property.le)).Nonstationary)
    (hMap : Continuous (fun r : Ioi N ↦
      (C.nativeStrip b r.val (hN.trans r.property.le)).map)) :
    Continuous (stageNativeQuotientRay C b N hN hNon) := by
  have hStrip : Continuous (fun r : Ioi N ↦
      C.nativeStrip b r.val (hN.trans r.property.le)) :=
    continuous_induced_rng.2 hMap
  exact (isQuotientMap_stripPoint (P.data b.stage) b.input b.output).continuous.comp
    (hStrip.subtype_mk hNon)

/-- Index two for the exact originally retained operator of a recovery.
The proper and base summands use their respective original operators;
the supplied base product family is fixed before the carrier and neck. -/
def stageRecoveredFullIndexTwo
    {axes : D → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
    {δ : ℝ} {hw : StageWeight G φ P δ}
    (Qbase : ∀ (i o : mixedStageChord G (P.data ∅) ∅)
      (u : JainFirst.Floer.Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    (C : StageCorrectionFamily P hw) (b : AllStageBrokenConfigurations G φ P)
    (R : ℝ) (hR : C.threshold ≤ R) : Prop :=
  match b with
  | .inl b =>
      (selectedSection G φ P hw b.1.property (C.nativeStrip (.inl b) R hR)).linearization.index = 2
  | .inr b =>
      let Q := Qbase b.1 b.2.1 (C.nativeStrip (.inr b) R hR)
      (fderiv ℝ Q.chart.sectionMap Q.center).index = 2

/-- Every point of the same continuous injective neck curve, at every
stage including the base, has a real coordinate in the original native
quotient. The cap and packet are the ones retained by initial selection. -/
theorem stageCorrection_allStages_exists_realCoordinate
    {axes : D → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
    {δ : ℝ} {hw : StageWeight G φ P δ}
    {rate cap : ℝ}
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    (Qbase : ∀ (i o : mixedStageChord G (P.data ∅) ∅)
      (u : JainFirst.Floer.Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    (C : StageCorrectionFamily P hw) (hRegular : AllStripsRegular G φ P hw)
    (b : AllStageBrokenConfigurations G φ P) (N : ℝ) (hN : C.threshold ≤ N)
    (hNon : ∀ r : Ioi N, (C.nativeStrip b r.val (hN.trans r.property.le)).Nonstationary)
    (hMap : Continuous (fun r : Ioi N ↦
      (C.nativeStrip b r.val (hN.trans r.property.le)).map))
    (hInjective : Injective (stageNativeQuotientRay C b N hN hNon))
    (hIndex : ∀ r : Ioi N, stageRecoveredFullIndexTwo Qbase C b r.val (hN.trans r.property.le))
    (r : Ioi N) :
    ∃ e : OpenPartialHomeomorph (StripModuli b.input b.output) ℝ,
      stageNativeQuotientRay C b N hN hNon r ∈ e.source ∧
      e (stageNativeQuotientRay C b N hN hNon r) = 0 := by
  have hContinuous := continuous_stageNativeQuotientRay C b N hN hNon hMap
  cases b with
  | inl b =>
      exact selectedStage_exists_realCoordinate_of_index_two G φ P hw hRegular b.1.property
        (C.nativeStrip (.inl b) r.val (hN.trans r.property.le)) (hNon r) (hIndex r)
  | inr b =>
      exact NativeBaseStageLocalFullness.baseStage_exists_realCoordinate_of_retained_index_two
        G φ P hPacket hCap hδcap
        (C.nativeStrip (.inr b) r.val (hN.trans r.property.le)) (hNon r)
        (Qbase b.1 b.2.1 (C.nativeStrip (.inr b) r.val (hN.trans r.property.le))) (hIndex r)
        (NativeCurveLocalFullness.not_isolated_of_continuous_injective_ray
          (stageNativeQuotientRay C (.inr b) N hN hNon) hContinuous hInjective r)

/-- On every member of the complete original carrier, every neighborhood
in the later open neck ray has a neighborhood image in the original
native quotient. This includes every base-stage broken configuration. -/
theorem stageCorrection_allStages_localFullness
    {axes : D → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
    {δ : ℝ} {hw : StageWeight G φ P δ}
    {rate cap : ℝ}
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    (Qbase : ∀ (i o : mixedStageChord G (P.data ∅) ∅)
      (u : JainFirst.Floer.Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    (C : StageCorrectionFamily P hw) (hRegular : AllStripsRegular G φ P hw)
    (b : AllStageBrokenConfigurations G φ P) (N : ℝ) (hN : C.threshold ≤ N)
    (hNon : ∀ r : Ioi N, (C.nativeStrip b r.val (hN.trans r.property.le)).Nonstationary)
    (hMap : Continuous (fun r : Ioi N ↦
      (C.nativeStrip b r.val (hN.trans r.property.le)).map))
    (hInjective : Injective (stageNativeQuotientRay C b N hN hNon))
    (hIndex : ∀ r : Ioi N, stageRecoveredFullIndexTwo Qbase C b r.val (hN.trans r.property.le))
    (r : Ioi N) {J : Set (Ioi N)} (hJ : J ∈ 𝓝 r) :
    stageNativeQuotientRay C b N hN hNon '' J ∈
      𝓝 (stageNativeQuotientRay C b N hN hNon r) := by
  have hContinuous := continuous_stageNativeQuotientRay C b N hN hNon hMap
  obtain ⟨e, he, _⟩ := stageCorrection_allStages_exists_realCoordinate
    hPacket hCap hδcap Qbase C hRegular b N hN hNon hMap hInjective hIndex r
  exact NativeCurveLocalFullness.subtype_image_mem_nhds_of_realCoordinate isOpen_Ioi
    hContinuous hInjective r e he hJ

/-- The literal coherent gluing curve is an open embedding on its later
open neck ray for every member of the complete original carrier. This
asserts local fullness without a compactification or global collar claim. -/
theorem stageCorrection_allStages_isOpenEmbedding
    {axes : D → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
    {δ : ℝ} {hw : StageWeight G φ P δ}
    {rate cap : ℝ}
    (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    (Qbase : ∀ (i o : mixedStageChord G (P.data ∅) ∅)
      (u : JainFirst.Floer.Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    (C : StageCorrectionFamily P hw) (hRegular : AllStripsRegular G φ P hw)
    (b : AllStageBrokenConfigurations G φ P) (N : ℝ) (hN : C.threshold ≤ N)
    (hNon : ∀ r : Ioi N, (C.nativeStrip b r.val (hN.trans r.property.le)).Nonstationary)
    (hMap : Continuous (fun r : Ioi N ↦
      (C.nativeStrip b r.val (hN.trans r.property.le)).map))
    (hInjective : Injective (stageNativeQuotientRay C b N hN hNon))
    (hIndex : ∀ r : Ioi N, stageRecoveredFullIndexTwo Qbase C b r.val (hN.trans r.property.le)) :
    IsOpenEmbedding (stageNativeQuotientRay C b N hN hNon) := by
  have hContinuous := continuous_stageNativeQuotientRay C b N hN hNon hMap
  apply NativeCurveLocalFullness.isOpenEmbedding_of_realCoordinates isOpen_Ioi hContinuous hInjective
  intro r
  obtain ⟨e, he, _⟩ := stageCorrection_allStages_exists_realCoordinate
    hPacket hCap hδcap Qbase C hRegular b N hN hNon hMap hInjective hIndex r
  exact ⟨e, he⟩

end JainFirst.Pairwise.NativeCoherentGluingLocalFullness
