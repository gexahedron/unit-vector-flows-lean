module

public import JainFirst.Unconditional.StageGluing.Recovery.Main

/-!
# Audit of the recovery lane `rcs` (enforced)

Every public theorem and every definition of `Recovery/` (`Family`, `Interfaces`, `Pointwise`, `Invariants`, `Jets`,
`Main`) depends only on the three standard axioms; each of the six action Props and both bundled forms is proved
with no hypothesis beyond its own binders.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageGluing.Recovery.Audit

open JainFirst.Unconditional.StageGluing.Recovery
open JainFirst JainFirst.Pairwise JainFirst.Analysis JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.StageRegularity

set_option autoImplicit false

/-! ## The six actions and the two bundles, with no hypothesis -/

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : StageSmoothRecovery G φ := stageSmoothRecovery G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : StagePhysicalEquation G φ := stagePhysicalEquation G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : StageFiniteEnergy G φ := stageFiniteEnergy G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : StageClassAddition G φ := stageClassAddition G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : ProperStageTotalEnergy G φ := properStageTotalEnergy G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : ProperStagePhysicalJets G φ := properStagePhysicalJets G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : StageRecovery G φ := stageRecovery G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : StageRecoveryOrder G φ := stageRecoveryOrder G φ

/-- The bundle is exactly the six action Props (hypothesis form). -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    StageSmoothRecovery G φ ∧ StagePhysicalEquation G φ ∧ StageFiniteEnergy G φ ∧ StageClassAddition G φ ∧
      ProperStageTotalEnergy G φ ∧ ProperStagePhysicalJets G φ :=
  by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;>
  · intro axes εL hε hπ rate δ cap F aL hPacket hcap hd P hw hreg
    have h := stageRecovery G φ hε hπ hPacket hcap hd P hw hreg
    first
      | exact h.1
      | exact h.2.1
      | exact h.2.2.1
      | exact h.2.2.2.1
      | exact h.2.2.2.2.1
      | exact h.2.2.2.2.2

/-- Actions 1–3 and 6 hold for every family, with no hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] {G : Graph V E}
    {φ : ∀ v, Fin 3 ≃ G.Incident v} {axes : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ} {hw : StageWeight G φ P δ}
    {hreg : AllStripsRegular G φ P hw}
    (A : AllStageCorrectionFamily P hw hreg) :
    SmoothRecoveryAt A ∧ PhysicalEquationAt A ∧ FiniteEnergyAt A ∧ PhysicalJetsAt A :=
  pointwiseProperties A

end JainFirst.Unconditional.StageGluing.Recovery.Audit


/-! ## Enforced axiom guards -/

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.correctedNativeStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.correctedNativeStrip

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.correctedNativeStrip_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.correctedNativeStrip_map

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.nonempty_allStageCorrectionFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.nonempty_allStageCorrectionFamily

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.allStageCorrectionFamily' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.allStageCorrectionFamily

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.allStageCorrectionFamily_congr' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.allStageCorrectionFamily_congr

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.correction_mem_region' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.correction_mem_region

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.sectionMap_correction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.sectionMap_correction

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.correction_norm_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.correction_norm_le

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.nativeStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.nativeStrip

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.nativeStrip_map' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.nativeStrip_map

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.nativeStrip_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.nativeStrip_eq

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.commonCorrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.commonCorrection

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.SmoothRecoveryAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.SmoothRecoveryAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.PhysicalEquationAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.PhysicalEquationAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.FiniteEnergyAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.FiniteEnergyAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.ClassAdditionAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.ClassAdditionAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.TotalEnergyAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.TotalEnergyAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.PhysicalJetsAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.PhysicalJetsAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.RecoveryProperties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.RecoveryProperties

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageSmoothRecovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageSmoothRecovery

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StagePhysicalEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StagePhysicalEquation

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageFiniteEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageFiniteEnergy

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageClassAddition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageClassAddition

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.ProperStageTotalEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.ProperStageTotalEnergy

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.ProperStagePhysicalJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.ProperStagePhysicalJets

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageRecovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageRecovery

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.StageRecoveryOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.StageRecoveryOrder

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.isCorrection_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.isCorrection_smooth

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.isCorrection_physicalEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.isCorrection_physicalEquation

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.isCorrection_finiteEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.isCorrection_finiteEnergy

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.isCorrection_nativeStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.isCorrection_nativeStrip

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.pointwise_at_action_zeros' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.pointwise_at_action_zeros

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.pointwise_of_isCorrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.pointwise_of_isCorrection

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.smoothRecoveryAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.smoothRecoveryAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.physicalEquationAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.physicalEquationAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.finiteEnergyAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.finiteEnergyAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.nativeStrip_smooth' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.nativeStrip_smooth

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.carrierLeftPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.carrierLeftPoint

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.carrierRightPoint' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.carrierRightPoint

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.left_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.left_point

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.right_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.right_point

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.left_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.left_energy

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.right_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.right_energy

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.left_polygonClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.left_polygonClass

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.right_polygonClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.right_polygonClass

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.exists_invariantNeck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.exists_invariantNeck

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.classAdditionAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.classAdditionAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.eventually_classAddition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.eventually_classAddition

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.exists_energyNeck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.exists_energyNeck

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.eventually_energyAddition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.eventually_energyAddition

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.tendsto_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.tendsto_energy

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.totalEnergyAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.totalEnergyAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.exists_nonstationaryNeck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.exists_nonstationaryNeck

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.eventually_nonstationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.eventually_nonstationary

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.quotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.quotient

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.quotient_energy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.quotient_energy

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.quotient_polygonClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.quotient_polygonClass

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.exists_quotientNeck' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.exists_quotientNeck

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.tendsto_energy_quotientPoints' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.tendsto_energy_quotientPoints

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.retainedZero_outer_displacement' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.retainedZero_outer_displacement

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.retainedZero_smooth_shifted_convergence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.retainedZero_smooth_shifted_convergence

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.tendsto_correction_norm' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.tendsto_correction_norm

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.physicalJetsAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.AllStageCorrectionFamily.physicalJetsAt

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.pointwiseProperties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.pointwiseProperties

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.recoveryProperties' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.recoveryProperties

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.stageSmoothRecovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.stageSmoothRecovery

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.stagePhysicalEquation' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.stagePhysicalEquation

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.stageFiniteEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.stageFiniteEnergy

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.stageClassAddition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.stageClassAddition

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.properStageTotalEnergy' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.properStageTotalEnergy

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.properStagePhysicalJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.properStagePhysicalJets

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.stageRecovery' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.stageRecovery

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.stageRecoveryOrder' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.stageRecoveryOrder

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.allStageCorrectionFamily_commonCorrection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.allStageCorrectionFamily_commonCorrection

/-- info: 'JainFirst.Unconditional.StageGluing.Recovery.allStageCorrectionFamily_correction_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Recovery.allStageCorrectionFamily_correction_eq
