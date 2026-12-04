module

public import JainFirst.Unconditional.EquationPassage.ConsumerFit

/-!
# Axiom audit of action `equation-convergence`

Every public theorem of `Gradient.lean`, `Extraction.lean`, `Transfer.lean`, `Straightened.lean`,
`TimeMap.lean`, `Upgrade.lean`, `Members.lean`, `Main.lean` and `ConsumerFit.lean` depends only on the
three standard axioms. The `example`s confirm that the interface statement `PrincipalEquationPassage`
of `Interfaces.lean` (the action) and its per-stage form are proved with no further hypothesis.
-/

/--
info: 'JainFirst.Unconditional.EquationPassage.convex_complexStrip'' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.convex_complexStrip'

/--
info: 'JainFirst.Unconditional.EquationPassage.exists_subseq_tendstoLocallyUniformlyOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.exists_subseq_tendstoLocallyUniformlyOn

/--
info: 'JainFirst.Unconditional.EquationPassage.limit_mem_lower' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.limit_mem_lower

/--
info: 'JainFirst.Unconditional.EquationPassage.limit_mem_upper' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.limit_mem_upper

/--
info: 'JainFirst.Unconditional.EquationPassage.exists_bound_forall_of_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.exists_bound_forall_of_eventually

/--
info: 'JainFirst.Unconditional.EquationPassage.norm_equivRealProdCLM_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.norm_equivRealProdCLM_le

/--
info: 'JainFirst.Unconditional.EquationPassage.fderivWithin_comp_complexMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.fderivWithin_comp_complexMap

/--
info: 'JainFirst.Unconditional.EquationPassage.norm_fderivWithin_comp_complexMap_le' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.norm_fderivWithin_comp_complexMap_le

/--
info: 'JainFirst.Unconditional.EquationPassage.equivRealProdCLM_symm_mem_ball' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.equivRealProdCLM_symm_mem_ball

/--
info: 'JainFirst.Unconditional.EquationPassage.real_energy_le_complex_energy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.real_energy_le_complex_energy

/--
info: 'JainFirst.Unconditional.EquationPassage.eventually_gradient_bound_near' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.eventually_gradient_bound_near

/--
info: 'JainFirst.Unconditional.EquationPassage.compact_gradient_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.compact_gradient_bound

/--
info: 'JainFirst.Unconditional.EquationPassage.compact_bound_of_local' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.compact_bound_of_local

/--
info: 'JainFirst.Unconditional.EquationPassage.exists_chart_lower_bound' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.exists_chart_lower_bound

/--
info: 'JainFirst.Unconditional.EquationPassage.eventually_transfer_bound_near' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.eventually_transfer_bound_near

/--
info: 'JainFirst.Unconditional.EquationPassage.compact_gradient_bound_transfer' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.compact_gradient_bound_transfer

/--
info: 'JainFirst.Unconditional.EquationPassage.complexStrip_subset_closure_interior' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.complexStrip_subset_closure_interior

/--
info: 'JainFirst.Unconditional.EquationPassage.homogeneous_edge_jet_bounds_off' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.homogeneous_edge_jet_bounds_off

/--
info: 'JainFirst.Unconditional.EquationPassage.homogeneous_interior_jet_bounds_off' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.homogeneous_interior_jet_bounds_off

/--
info: 'JainFirst.Unconditional.EquationPassage.homogeneous_jets_off' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.homogeneous_jets_off

/--
info: 'JainFirst.Unconditional.EquationPassage.jets_comp_timeMap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.jets_comp_timeMap

/--
info: 'JainFirst.Unconditional.EquationPassage.mfderiv_realRead' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.mfderiv_realRead

/--
info: 'JainFirst.Unconditional.EquationPassage.straightened_complexMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.straightened_complexMap_eq

/--
info: 'JainFirst.Unconditional.EquationPassage.floerEquationAt_of_straightened' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.floerEquationAt_of_straightened

/--
info: 'JainFirst.Unconditional.EquationPassage.principalLimit_of_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.principalLimit_of_tendsto

/--
info: 'JainFirst.Unconditional.EquationPassage.equationPassageAt_of_smallEnergy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.equationPassageAt_of_smallEnergy

/--
info: 'JainFirst.Unconditional.EquationPassage.stageEquationPassageAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.stageEquationPassageAt

/--
info: 'JainFirst.Unconditional.EquationPassage.member_smallEnergyGradient' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.member_smallEnergyGradient

/--
info: 'JainFirst.Unconditional.EquationPassage.member_equationPassageAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.member_equationPassageAt

/--
info: 'JainFirst.Unconditional.EquationPassage.principalEquationPassage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.principalEquationPassage

/--
info: 'JainFirst.Unconditional.EquationPassage.tendstoLocallyUniformlyOn_comp_tendsto' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.tendstoLocallyUniformlyOn_comp_tendsto

/--
info: 'JainFirst.Unconditional.EquationPassage.windowEnergySmall_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.windowEnergySmall_comp

/--
info: 'JainFirst.Unconditional.EquationPassage.principalLimit_comp' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.principalLimit_comp

/--
info: 'JainFirst.Unconditional.EquationPassage.stripJetConverges_of_principalLimit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.stripJetConverges_of_principalLimit

/--
info: 'JainFirst.Unconditional.EquationPassage.levelStripMap_eqOn_shift' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.levelStripMap_eqOn_shift

/--
info: 'JainFirst.Unconditional.EquationPassage.unaryStripData_of_actualMarkedData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.unaryStripData_of_actualMarkedData

/--
info: 'JainFirst.Unconditional.EquationPassage.principalLevel_clauses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.EquationPassage.principalLevel_clauses

namespace JainFirst.Unconditional.EquationPassage

open JainFirst.Floer JainFirst.Pairwise JainFirst.Unconditional.OrdinaryStage

set_option autoImplicit false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)

/-- The action: no hypothesis. -/
example : PrincipalEquationPassage G φ a F aL := principalEquationPassage G φ a F aL

/-- The per-stage form, one threshold for all stages of a member: no hypothesis. -/
example (P : OrdinaryStageFamily G φ a F aL) :
    ∃ δ > 0, ∀ s : Finset E, EquationPassageAt (P.data s) G.vertexConstraint (edgeStage s) δ :=
  member_equationPassageAt G φ P

end JainFirst.Unconditional.EquationPassage
