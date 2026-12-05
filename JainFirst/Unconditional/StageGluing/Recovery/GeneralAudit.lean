module

public import JainFirst.Unconditional.StageGluing.Recovery.GeneralInvariants

/-!
# Audit of the general correction families (`General.lean`, `GeneralInvariants.lean`), enforced

Every public declaration depends only on the three standard axioms. Every general family has actions 1–3 and 6 with no
hypothesis, and all six with a finite carrier; pair families over a finite carrier assemble into a carrier family with
the same zeros; the published retained family is a general family with all six properties under the hypotheses of
`StageCompletedCorrection`.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageGluing.Recovery.GeneralAudit

open JainFirst.Unconditional.StageGluing.Recovery
open JainFirst JainFirst.Pairwise JainFirst.Analysis JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.StageRegularity
open JainFirst.Pairwise.NativeBaseStage (OriginalLocalPacket)
open JainFirst.Pairwise.NativeBaseStageRetained (BaseModelWeightCap)
open JainFirst.Unconditional.StageGluing.Frames (retainedFrames)
open JainFirst.Unconditional.StageGluing.BaseCorrection
  (AllStageBrokenConfigurations finite_allStageBrokenConfigurations)

set_option autoImplicit false

/-- Actions 1–3 and 6 for every general family, with no hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    (S : StageCorrectionFamily P hw) :
    General.SmoothRecoveryAt S ∧ General.PhysicalEquationAt S ∧ General.FiniteEnergyAt S ∧
      General.PhysicalJetsAt S :=
  ⟨General.smoothRecoveryAt S, General.physicalEquationAt S, General.finiteEnergyAt S, General.physicalJetsAt S⟩

/-- All six for every general family with a finite carrier, with no further hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    (S : StageCorrectionFamily P hw) (hFin : Finite (AllStageBrokenConfigurations G φ P)) :
    General.RecoveryProperties S :=
  General.recoveryProperties S hFin

/-- Pair families over a finite carrier assemble, with the same inverses and zeros. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    (hFin : Finite (AllStageBrokenConfigurations G φ P))
    (C : ∀ b : AllStageBrokenConfigurations G φ P,
      PairCorrectionFamily (retainedFrames G φ hw b.left.val b.right.val)) :
    ∃ S : StageCorrectionFamily P hw, (∀ b, (C b).threshold ≤ S.threshold) ∧
      ∀ (b : AllStageBrokenConfigurations G φ P) (R : ℝ) (hR : S.threshold ≤ R),
        ∃ h : (C b).threshold ≤ R, S.inverse b R hR = (C b).inverse R h ∧
          S.correction b R hR = (C b).correction R h :=
  StageCorrectionFamily.exists_ofPairs hFin C

/-- The published retained family, as a general family, has all six properties under the hypotheses of
`StageCompletedCorrection`; its published predicates are the general ones. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {εL : ℝ} (hε : 0 < εL) (hπ : εL < Real.pi) {rate δ cap : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (hPacket : OriginalLocalPacket εL hε hπ rate δ F aL) (hcap : BaseModelWeightCap G φ εL cap)
    (hd : δ < cap) (P : OrdinaryStageFamily G φ axes F aL) (hw : StageWeight G φ P δ)
    (hreg : AllStripsRegular G φ P hw) :
    General.RecoveryProperties (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg).toGeneral ∧
      (RecoveryProperties (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg) ↔
        General.RecoveryProperties (allStageCorrectionFamily G φ hε hπ hPacket hcap hd P hw hreg).toGeneral) :=
  ⟨General.recoveryProperties _ (finite_allStageBrokenConfigurations G φ hPacket P hw hreg),
    General.recoveryProperties_toGeneral _⟩

end JainFirst.Unconditional.StageGluing.Recovery.GeneralAudit

/-! ## Enforced axiom guards -/

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.correction_mem_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.correction_mem_region

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.sectionMap_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.sectionMap_correction

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.correction_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.correction_norm_le

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.nativeStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.nativeStrip

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.nativeStrip_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.nativeStrip_map

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.smooth

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.physicalEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.physicalEquation

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.finiteEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.finiteEnergy

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.tendsto_correction_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.tendsto_correction_norm

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.smooth_shifted_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.smooth_shifted_convergence

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.toPair' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.toPair

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.toPair_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.toPair_threshold

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.toPair_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.toPair_correction

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.toPair_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.toPair_inverse

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.nativeStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.nativeStrip

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.nativeStrip_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.nativeStrip_map

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.toPair_nativeStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.toPair_nativeStrip

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.exists_ofPairs' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.exists_ofPairs

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.toGeneral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.toGeneral

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.toGeneral_rate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.toGeneral_rate

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.toGeneral_inverseBound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.toGeneral_inverseBound

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.toGeneral_constant' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.toGeneral_constant

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.toGeneral_radius' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.toGeneral_radius

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.toGeneral_threshold' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.toGeneral_threshold

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.toGeneral_inverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.toGeneral_inverse

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.toGeneral_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.toGeneral_correction

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.toGeneral_nativeStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.toGeneral_nativeStrip

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.General.SmoothRecoveryAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.General.SmoothRecoveryAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.General.PhysicalEquationAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.General.PhysicalEquationAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.General.FiniteEnergyAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.General.FiniteEnergyAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.General.ClassAdditionAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.General.ClassAdditionAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.General.TotalEnergyAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.General.TotalEnergyAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.General.PhysicalJetsAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.General.PhysicalJetsAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.General.RecoveryProperties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.General.RecoveryProperties

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.General.smoothRecoveryAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.General.smoothRecoveryAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.General.physicalEquationAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.General.physicalEquationAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.General.finiteEnergyAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.General.finiteEnergyAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.General.physicalJetsAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.General.physicalJetsAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.General.smoothRecoveryAt_toGeneral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.General.smoothRecoveryAt_toGeneral

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.General.physicalEquationAt_toGeneral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.General.physicalEquationAt_toGeneral

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.General.finiteEnergyAt_toGeneral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.General.finiteEnergyAt_toGeneral

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.General.classAdditionAt_toGeneral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.General.classAdditionAt_toGeneral

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.General.totalEnergyAt_toGeneral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.General.totalEnergyAt_toGeneral

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.General.physicalJetsAt_toGeneral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.General.physicalJetsAt_toGeneral

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.General.recoveryProperties_toGeneral' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.General.recoveryProperties_toGeneral

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.eventually_polygonClass_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.eventually_polygonClass_add

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.eventually_energy_add' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.eventually_energy_add

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.eventually_nonstationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.eventually_nonstationary

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.tendsto_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.tendsto_energy

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.quotient

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.quotient_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.quotient_energy

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.quotient_polygonClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.PairCorrectionFamily.quotient_polygonClass

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.exists_invariantNeck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.exists_invariantNeck

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.eventually_classAddition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.eventually_classAddition

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.exists_energyNeck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.exists_energyNeck

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.eventually_energyAddition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.eventually_energyAddition

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.tendsto_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.tendsto_energy

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.exists_nonstationaryNeck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.exists_nonstationaryNeck

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.eventually_nonstationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.eventually_nonstationary

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.quotient

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.quotient_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.quotient_energy

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.quotient_polygonClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.quotient_polygonClass

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.exists_quotientNeck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.exists_quotientNeck

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.tendsto_energy_quotientPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageCorrectionFamily.tendsto_energy_quotientPoints

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.General.classAdditionAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.General.classAdditionAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.General.totalEnergyAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.General.totalEnergyAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.General.recoveryProperties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.General.recoveryProperties
