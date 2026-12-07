module

public import JainFirst.Pairwise.NativeOrdinaryCoherentIndexPacket
public import JainFirst.Pairwise.NativeOrdinaryCoherentContinuityApplication
public import JainFirst.Unconditional.StageCoherentCorrections.General

/-!
# Index two for the published coherent ordinary family

The coherent producer's literal projection `K.toGeneral` is `K.family`.
Apply the full-carrier index theorem to that projection, preserving the
original packet, positive weight, regularity and caller's retained base
product family. The packet's existing finite-chain law suffices at every
original packet weight. Only the common neck threshold is increased.

The open-ray readout is the one needed by native local fullness. The
constructor corollaries apply to the actual coherent-family producer at
the supplied source threshold and phase slices: they choose that family
once, before proving its properties. The final theorem gives one family
with full-map continuity and index two. No packet, weight or product is
selected again.
-/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeOrdinaryCoherentIndex

open Floer Floer.V4 NativeInterface.V2 TrineAmbient
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Recovery
  JainFirst.Unconditional.StageGluing.BaseCorrection
  JainFirst.Unconditional.StageCoherentCorrections
open NativeBaseStage NativeBaseStageRetained
  NativeOrdinaryTwistedSpliceSource NativeOrdinaryPhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance coherentIndexApplicationFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {ε : ℝ} (F : TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL)
  {δ : ℝ} (hw : StageWeight G φ P δ)

local notation "BaseChord" => mixedStageChord G (P.data ∅) ∅
local notation "Choice" i:max o:max u:max => RetainedBaseProductChoice G φ F aL P δ i o u

/-- Every literal native recovery of the supplied published coherent
family has full index two past one common neck, on the complete original
carrier. The base derivative is at the caller's SAME retained product
chart and center; proper stages use the SAME selected physical section. -/
theorem exists_coherentFullDerivativeIndexTwoNeck
    {rate : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRegular : AllStripsRegular G φ P hw)
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    {S : AllStageTwistedSourceThreshold G φ hw}
    {C : AllStagePhysicalPhaseSlices G φ hw S} (K : StageCoherentCorrectionFamily S C) :
    ∃ N : ℝ, ∃ hN : K.toGeneral.threshold ≤ N,
      ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
        match b with
        | .inl b =>
            (selectedSection G φ P hw b.1.property
              (K.toGeneral.nativeStrip (.inl b) R (hN.trans hR))).linearization.index = 2
        | .inr b =>
            (fderiv ℝ (Q b.1 b.2.1 (K.toGeneral.nativeStrip (.inr b) R (hN.trans hR))).chart.sectionMap
              (Q b.1 b.2.1 (K.toGeneral.nativeStrip (.inr b) R (hN.trans hR))).center).index = 2 :=
  exists_packetFullDerivativeIndexTwoNeck
    G φ F aL P hw hPacket hRegular Q K.toGeneral

/-- The same coherent-family conclusion on the later OPEN ray. This
matches the full-index input of the all-stage native local-fullness
consumer, with unchanged recovery and unchanged retained base product. -/
theorem exists_coherentFullDerivativeIndexTwoOpenRay
    {rate : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRegular : AllStripsRegular G φ P hw)
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    {S : AllStageTwistedSourceThreshold G φ hw}
    {C : AllStagePhysicalPhaseSlices G φ hw S} (K : StageCoherentCorrectionFamily S C) :
    ∃ N : ℝ, ∃ hN : K.toGeneral.threshold ≤ N,
      ∀ (b : AllStageBrokenConfigurations G φ P) (r : Ioi N),
        match b with
        | .inl b =>
            (selectedSection G φ P hw b.1.property
              (K.toGeneral.nativeStrip (.inl b) r.val (hN.trans r.property.le))).linearization.index = 2
        | .inr b =>
            (fderiv ℝ
              (Q b.1 b.2.1 (K.toGeneral.nativeStrip (.inr b) r.val (hN.trans r.property.le))).chart.sectionMap
              (Q b.1 b.2.1 (K.toGeneral.nativeStrip (.inr b) r.val (hN.trans r.property.le))).center).index = 2 := by
  obtain ⟨N, hN, hIndex⟩ :=
    exists_coherentFullDerivativeIndexTwoNeck G φ F aL P hw hPacket hRegular Q K
  exact ⟨N, hN, fun b r ↦ hIndex b r.val r.property.le⟩

/-- Apply index two to the family chosen ONCE by the published constructor
at the original source threshold and phase slices. The `let` fixes that
actual family before the conclusion; no independent correction family is
selected to obtain the index property. The finite-chain law is already
part of the same original packet at its unchanged weight. -/
theorem constructedCoherent_exists_fullDerivativeIndexTwoNeck
    {rate cap : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRegular : AllStripsRegular G φ P hw)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    (S : AllStageTwistedSourceThreshold G φ hw)
    (C : AllStagePhysicalPhaseSlices G φ hw S) :
    let K := Classical.choice
      (nonempty_stageCoherentCorrectionFamily hPacket hRegular hCap hδcap S C)
    ∃ N : ℝ, ∃ hN : K.toGeneral.threshold ≤ N,
      ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
        match b with
        | .inl b =>
            (selectedSection G φ P hw b.1.property
              (K.toGeneral.nativeStrip (.inl b) R (hN.trans hR))).linearization.index = 2
        | .inr b =>
            (fderiv ℝ (Q b.1 b.2.1 (K.toGeneral.nativeStrip (.inr b) R (hN.trans hR))).chart.sectionMap
              (Q b.1 b.2.1 (K.toGeneral.nativeStrip (.inr b) R (hN.trans hR))).center).index = 2 :=
  exists_coherentFullDerivativeIndexTwoNeck G φ F aL P hw hPacket hRegular Q
    (Classical.choice (nonempty_stageCoherentCorrectionFamily hPacket hRegular hCap hδcap S C))

/-- One actual producer witness carries BOTH properties. Its full native
maps are continuous on its original closed ray for every carrier member,
and one later common neck gives full index two at the same retained
operators for every member, including the base. The witness is chosen
before either property is proved, from the original packet and cap. -/
theorem exists_coherentFamily_with_continuity_and_fullDerivativeIndexTwo
    {rate cap : ℝ} (hPacket : OriginalLocalPacket ε P.local_pos P.local_lt_pi rate δ F aL)
    (hRegular : AllStripsRegular G φ P hw)
    (hCap : BaseModelWeightCap G φ ε cap) (hδcap : δ < cap)
    (Q : ∀ (i o : BaseChord) (u : Strip (P.data ∅) i o), Choice i o u)
    (S : AllStageTwistedSourceThreshold G φ hw)
    (C : AllStagePhysicalPhaseSlices G φ hw S) :
    ∃ K : StageCoherentCorrectionFamily S C,
      (∀ b : AllStageBrokenConfigurations G φ P,
        Continuous (fun r : Ici K.toGeneral.threshold ↦
          (K.toGeneral.nativeStrip b r.val r.property).map)) ∧
      ∃ N : ℝ, ∃ hN : K.toGeneral.threshold ≤ N,
        ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : N ≤ R),
          match b with
          | .inl b =>
              (selectedSection G φ P hw b.1.property
                (K.toGeneral.nativeStrip (.inl b) R (hN.trans hR))).linearization.index = 2
          | .inr b =>
              (fderiv ℝ (Q b.1 b.2.1 (K.toGeneral.nativeStrip (.inr b) R (hN.trans hR))).chart.sectionMap
                (Q b.1 b.2.1 (K.toGeneral.nativeStrip (.inr b) R (hN.trans hR))).center).index = 2 := by
  let K := Classical.choice
    (nonempty_stageCoherentCorrectionFamily hPacket hRegular hCap hδcap S C)
  exact ⟨K, (fun b ↦ K.continuous_nativeStrip_map b),
    exists_coherentFullDerivativeIndexTwoNeck G φ F aL P hw hPacket hRegular Q K⟩

end JainFirst.Pairwise.NativeOrdinaryCoherentIndex
