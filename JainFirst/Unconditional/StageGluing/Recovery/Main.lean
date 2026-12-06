module

public import JainFirst.Unconditional.StageGluing.Recovery.Pointwise
public import JainFirst.Unconditional.StageGluing.Recovery.Invariants
public import JainFirst.Unconditional.StageGluing.Recovery.Jets

/-!
# Recovery of the selected-stage completed correction: closing theorems

Lane `rcs`. The six actions that were Conditional on `strip-gluing--stage-completed-correction`, for the retained
all-stage correction family `allStageCorrectionFamily` (`Family.lean`) of the completed-correction action
(`BaseCorrection/Main.lean`, `stageCompletedCorrection`):

| action | frozen Prop (`Interfaces.lean`) | closing theorem |
|---|---|---|
| `strip-gluing--stage-smooth-recovery` | `StageSmoothRecovery` | `stageSmoothRecovery` |
| `strip-gluing--stage-physical-equation` | `StagePhysicalEquation` | `stagePhysicalEquation` |
| `strip-gluing--stage-finite-energy` | `StageFiniteEnergy` | `stageFiniteEnergy` |
| `strip-gluing--stage-class-addition` | `StageClassAddition` | `stageClassAddition` |
| `gluing-convergence--proper-stage-total-energy` | `ProperStageTotalEnergy` | `properStageTotalEnergy` |
| `gluing-convergence--proper-stage-physical-jets` | `ProperStagePhysicalJets` | `properStagePhysicalJets` |

Each closing theorem proves its Prop with no hypothesis beyond the Prop's own binders (those of
`StageCompletedCorrection`). Actions 1–3 and 6 are proved from `Pointwise.lean` and `Jets.lean` only (no class or
energy lemma); actions 4 and 5 from `Invariants.lean`, with the finiteness of the carrier
(`finite_allStageBrokenConfigurations`, from the packet). `pointwiseProperties` gives actions 1–3 and 6 for every
family, `recoveryProperties` all six for every family with a finite carrier; `stageRecovery` and `stageRecoveryOrder`
are the two bundled forms.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set Topology TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.StageGluing.Recovery

open JainFirst JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Pairwise
open JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageRegularity
open JainFirst.Pairwise.NativeBaseStage (OriginalLocalPacket)
open JainFirst.Pairwise.NativeBaseStageRetained (BaseModelWeightCap)
open JainFirst.Unconditional.StageGluing.Frames (RetainedFrames retainedFrames)
open JainFirst.Unconditional.StageGluing.Correction (retainedCorrection)
open JainFirst.Unconditional.StageGluing.BaseCorrection
  (AllStageBrokenConfigurations CommonCorrection finite_allStageBrokenConfigurations)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

local instance recoveryMainFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Actions 1–3 and 6 for every all-stage correction family** (no hypothesis; no class or energy lemma). -/
theorem pointwiseProperties {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    {hreg : AllStripsRegular G φ P hw} (A : AllStageCorrectionFamily P hw hreg) :
    SmoothRecoveryAt A ∧ PhysicalEquationAt A ∧ FiniteEnergyAt A ∧ PhysicalJetsAt A :=
  ⟨A.smoothRecoveryAt, A.physicalEquationAt, A.finiteEnergyAt, A.physicalJetsAt⟩

/-- **The six properties for every all-stage correction family with a finite carrier** (in particular for the
retained one). -/
theorem recoveryProperties {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    {G : Graph V E} {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    {hreg : AllStripsRegular G φ P hw} (A : AllStageCorrectionFamily P hw hreg)
    (hFin : Finite (AllStageBrokenConfigurations G φ P)) : RecoveryProperties A :=
  ⟨A.smoothRecoveryAt, A.physicalEquationAt, A.finiteEnergyAt, A.classAdditionAt hFin, A.totalEnergyAt hFin,
    A.physicalJetsAt⟩

/-- **Action `strip-gluing--stage-smooth-recovery`, closed** (frozen `StageSmoothRecovery`). -/
theorem stageSmoothRecovery {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : StageSmoothRecovery G φ := by
  intro axes εL hε hπ rate δ cap F aL hPacket hcap hd P hw hreg
  exact (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg).smoothRecoveryAt

/-- **Action `strip-gluing--stage-physical-equation`, closed** (frozen `StagePhysicalEquation`). -/
theorem stagePhysicalEquation {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : StagePhysicalEquation G φ := by
  intro axes εL hε hπ rate δ cap F aL hPacket hcap hd P hw hreg
  exact (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg).physicalEquationAt

/-- **Action `strip-gluing--stage-finite-energy`, closed** (frozen `StageFiniteEnergy`). -/
theorem stageFiniteEnergy {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : StageFiniteEnergy G φ := by
  intro axes εL hε hπ rate δ cap F aL hPacket hcap hd P hw hreg
  exact (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg).finiteEnergyAt

/-- **Action `strip-gluing--stage-class-addition`, closed** (frozen `StageClassAddition`). -/
theorem stageClassAddition {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : StageClassAddition G φ := by
  intro axes εL hε hπ rate δ cap F aL hPacket hcap hd P hw hreg
  exact (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg).classAdditionAt
    (finite_allStageBrokenConfigurations G φ hPacket P hw hreg)

/-- **Action `gluing-convergence--proper-stage-total-energy`, closed** (frozen `ProperStageTotalEnergy`). -/
theorem properStageTotalEnergy {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : ProperStageTotalEnergy G φ := by
  intro axes εL hε hπ rate δ cap F aL hPacket hcap hd P hw hreg
  exact (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg).totalEnergyAt
    (finite_allStageBrokenConfigurations G φ hPacket P hw hreg)

/-- **Action `gluing-convergence--proper-stage-physical-jets`, closed** (frozen `ProperStagePhysicalJets`). -/
theorem properStagePhysicalJets {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : ProperStagePhysicalJets G φ := by
  intro axes εL hε hπ rate δ cap F aL hPacket hcap hd P hw hreg
  exact (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg).physicalJetsAt

/-- **The six actions together, hypothesis form** (frozen `StageRecovery`). -/
theorem stageRecovery {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : StageRecovery G φ := by
  intro axes εL hε hπ rate δ cap F aL hPacket hcap hd P hw hreg
  exact recoveryProperties _ (finite_allStageBrokenConfigurations G φ hPacket P hw hreg)

/-- **The six actions together, order-of-choices form** (frozen `StageRecoveryOrder`), from the order-of-choices
form of the completed-correction action (`stageCompletedCorrectionOrder`): the same joint initial selector, packet,
base cap and `mixed-regularity` member, and the retained family with these very packet and cap. -/
theorem stageRecoveryOrder {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : StageRecoveryOrder G φ := by
  intro axes ha
  obtain ⟨cap, hcap, hsel⟩ := BaseCorrection.stageCompletedCorrectionOrder G φ axes ha
  refine ⟨cap, hcap, fun {εL} hε hπ ↦ ?_⟩
  obtain ⟨rate, hrate, δ, hδ, hδc, F, aL, hPacket, ⟨baseCap, hBase, hdb⟩, hW, hP⟩ := hsel hε hπ
  refine ⟨rate, hrate, δ, hδ, hδc, F, aL, hPacket, baseCap, hBase, hdb, hW, fun P₀ ↦ ?_⟩
  obtain ⟨P, hPP, hcorr⟩ := hP P₀
  refine ⟨P, hPP, fun hw ↦ ?_⟩
  obtain ⟨hreg, -⟩ := hcorr hw
  exact ⟨hreg, recoveryProperties _ (finite_allStageBrokenConfigurations G φ hPacket P hw hreg)⟩

/-- **The retained family witnesses the completed-correction action** with its own constants and threshold. -/
theorem allStageCorrectionFamily_commonCorrection {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) {rate δ cap : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) (hcap : BaseModelWeightCap G φ εL cap)
    (hd : δ < cap) (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)
    (hreg : AllStripsRegular G φ P hw) :
    CommonCorrection P hw hreg :=
  (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg).commonCorrection

/-- **At the stages `s ≠ ∅` the retained zeros are literally the retained corrections** of
`strip-gluing--stage-pair-correction`. -/
theorem allStageCorrectionFamily_correction_eq {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) {rate δ cap : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) (hcap : BaseModelWeightCap G φ εL cap)
    (hd : δ < cap) (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)
    (hreg : AllStripsRegular G φ P hw) (b : AllStageBrokenConfigurations G φ P) (R : ℝ)
    (hR : (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg).threshold ≤ R) (hs : b.stage ≠ ∅) :
    ∃ hle : (retainedCorrection hw hreg hs b.left.val b.right.val).start ≤ R,
      (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg).inverse b R hR =
          (retainedCorrection hw hreg hs b.left.val b.right.val).inverse R hle ∧
        (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg).correction b R hR =
          (retainedCorrection hw hreg hs b.left.val b.right.val).correction R hle :=
  (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg).proper b R hR hs

end JainFirst.Unconditional.StageGluing.Recovery
