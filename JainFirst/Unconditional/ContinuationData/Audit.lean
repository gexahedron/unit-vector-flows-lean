module

public import JainFirst.Unconditional.ContinuationData.ConsumerFit

/-!
# Axiom audit of action `continuation-data`

Every public theorem of `ScalarHilbert.lean`, `PerturbationCore.lean`, `CompactPairs.lean`,
`CylindricalMoving.lean`, `Main.lean`, and `ConsumerFit.lean` depends only on the three standard
axioms `[propext, Classical.choice, Quot.sound]`. The `example`s confirm that the acceptance
statement `AdmissibleContinuationFamilies` of `Interfaces.lean` is proved with zero extra
hypotheses.
-/

/--
info: 'JainFirst.Unconditional.ContinuationData.contDiff_scalarHilbertMap_eval' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.contDiff_scalarHilbertMap_eval

/--
info: 'JainFirst.Unconditional.ContinuationData.denseRange_scalarHilbertMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.denseRange_scalarHilbertMap

/--
info: 'JainFirst.Unconditional.ContinuationData.scalarHilbertMap_norm_iteratedFDeriv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.scalarHilbertMap_norm_iteratedFDeriv_le

/--
info: 'JainFirst.Unconditional.ContinuationData.scalarHilbertMap_abs_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.scalarHilbertMap_abs_le

/--
info: 'JainFirst.Unconditional.ContinuationData.scalarHilbertMap_norm_fderiv_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.scalarHilbertMap_norm_fderiv_le

/--
info: 'JainFirst.Unconditional.ContinuationData.exists_seq_tendsto_scalarHilbertReading_one' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.exists_seq_tendsto_scalarHilbertReading_one

/--
info: 'JainFirst.Unconditional.ContinuationData.exists_seq_uniform_C1_approx' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.exists_seq_uniform_C1_approx

/--
info: 'JainFirst.Unconditional.ContinuationData.exists_admissibleContinuationFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.exists_admissibleContinuationFamily

/--
info: 'JainFirst.Unconditional.ContinuationData.cylindricalContinuationBetween_boundary_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.cylindricalContinuationBetween_boundary_eq

/--
info: 'JainFirst.Unconditional.ContinuationData.exists_compactContinuationFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.exists_compactContinuationFamily

/--
info: 'JainFirst.Unconditional.ContinuationData.ordinaryStage_compactContinuationFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.ordinaryStage_compactContinuationFamily

/--
info: 'JainFirst.Unconditional.ContinuationData.ordinaryToCylindrical_compactContinuationFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.ordinaryToCylindrical_compactContinuationFamily

/--
info: 'JainFirst.Unconditional.ContinuationData.finiteStripParameter_stripParameter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.finiteStripParameter_stripParameter

/--
info: 'JainFirst.Unconditional.ContinuationData.movingBoundaryClock_mem_Icc' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.movingBoundaryClock_mem_Icc

/--
info: 'JainFirst.Unconditional.ContinuationData.movingBoundaryClock_chordStart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.movingBoundaryClock_chordStart

/--
info: 'JainFirst.Unconditional.ContinuationData.movingBoundaryClock_chordFinish' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.movingBoundaryClock_chordFinish

/--
info: 'JainFirst.Unconditional.ContinuationData.movingBoundaryClock_stripParameter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.movingBoundaryClock_stripParameter

/--
info: 'JainFirst.Unconditional.ContinuationData.movingBoundaryClock_nonpos' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.movingBoundaryClock_nonpos

/--
info: 'JainFirst.Unconditional.ContinuationData.movingBoundaryClock_one_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.movingBoundaryClock_one_le

/--
info: 'JainFirst.Unconditional.ContinuationData.contDiff_movingBoundaryClock_stripParameter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.contDiff_movingBoundaryClock_stripParameter

/--
info: 'JainFirst.Unconditional.ContinuationData.contDiff_movingProfile_stripParameter' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.contDiff_movingProfile_stripParameter

/--
info: 'JainFirst.Unconditional.ContinuationData.movingProfile_eq_shear' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.movingProfile_eq_shear

/--
info: 'JainFirst.Unconditional.ContinuationData.contMDiff_cylAmbientInclusion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.contMDiff_cylAmbientInclusion

/--
info: 'JainFirst.Unconditional.ContinuationData.contMDiffOn_cylAmbientNormalize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.contMDiffOn_cylAmbientNormalize

/--
info: 'JainFirst.Unconditional.ContinuationData.leftInverse_cylAmbientNormalize' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.leftInverse_cylAmbientNormalize

/--
info: 'JainFirst.Unconditional.ContinuationData.isCompact_cylindricalCompactPerturbationRegion' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.isCompact_cylindricalCompactPerturbationRegion

/--
info: 'JainFirst.Unconditional.ContinuationData.tight_window_subset_interior_confinement' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.tight_window_subset_interior_confinement

/--
info: 'JainFirst.Unconditional.ContinuationData.compl_cylindricalOpen_subset_closure_compl_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.compl_cylindricalOpen_subset_closure_compl_compact

/--
info: 'JainFirst.Unconditional.ContinuationData.exists_cylindricalContinuationFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.exists_cylindricalContinuationFamily

/--
info: 'JainFirst.Unconditional.ContinuationData.cylindricalFamily_lower_structure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.cylindricalFamily_lower_structure

/--
info: 'JainFirst.Unconditional.ContinuationData.cylindricalFamily_end_fibre_structure' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.cylindricalFamily_end_fibre_structure

/--
info: 'JainFirst.Unconditional.ContinuationData.admissibleContinuationFamilies' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.admissibleContinuationFamilies

/--
info: 'JainFirst.Unconditional.ContinuationData.hilbertParameterSection_memLp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.hilbertParameterSection_memLp

/--
info: 'JainFirst.Unconditional.ContinuationData.hilbertParameterMap_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.hilbertParameterMap_ae_eq

/--
info: 'JainFirst.Unconditional.ContinuationData.surjective_universal_of_admissibleContinuationFamily' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.surjective_universal_of_admissibleContinuationFamily

/--
info: 'JainFirst.Unconditional.ContinuationData.surjective_universal_compact' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.surjective_universal_compact

/--
info: 'JainFirst.Unconditional.ContinuationData.surjective_universal_cylindrical' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.surjective_universal_cylindrical

/--
info: 'JainFirst.Unconditional.ContinuationData.escaping_end_window_of_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.escaping_end_window_of_admissible

/--
info: 'JainFirst.Unconditional.ContinuationData.uniform_energy_bound_on_ball_of_admissible' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationData.uniform_energy_bound_on_ball_of_admissible

namespace JainFirst.Unconditional.ContinuationData.AuditCheck

open JainFirst.Floer JainFirst.Pairwise JainFirst.Unconditional.ContinuationData

set_option autoImplicit false

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    AdmissibleContinuationFamilies G φ :=
  admissibleContinuationFamilies G φ

end JainFirst.Unconditional.ContinuationData.AuditCheck
