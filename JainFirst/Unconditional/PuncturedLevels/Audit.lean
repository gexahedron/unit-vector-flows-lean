module

public import JainFirst.Unconditional.PuncturedLevels.Members

/-!
# Axiom audit of the punctured principal-level clauses

Every public theorem of `Jets.lean`, `MapClause.lean` and `Members.lean` depends only on the three
standard axioms. The `example`s confirm that each interface statement of `Interfaces.lean`
(`PrincipalJetBridge`, `PuncturedMapClause`, `PuncturedVertexMapClause`, `PuncturedVertexSmoothClause`,
`PuncturedPrincipalLevelClauses`) is proved with no further hypothesis, that every member has a
threshold of its member statement (the one of `principalEquationPassage`), and that the `Z = ∅`
re-proof has exactly the type of `EquationPassage.principalLevel_clauses`.
-/

/--
info: 'JainFirst.Unconditional.PuncturedLevels.isOpen_compl_finset' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.isOpen_compl_finset

/--
info: 'JainFirst.Unconditional.PuncturedLevels.iteratedFDerivWithin_window_congr' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.iteratedFDerivWithin_window_congr

/--
info: 'JainFirst.Unconditional.PuncturedLevels.stripJetConvergesOff_empty_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.stripJetConvergesOff_empty_iff

/--
info: 'JainFirst.Unconditional.PuncturedLevels.StripJetConverges.off' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.StripJetConverges.off

/--
info: 'JainFirst.Unconditional.PuncturedLevels.StripJetConvergesOff.mono' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.StripJetConvergesOff.mono

/--
info: 'JainFirst.Unconditional.PuncturedLevels.principalJetBridge' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.principalJetBridge

/--
info: 'JainFirst.Unconditional.PuncturedLevels.allChart_off_core' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.allChart_off_core

/--
info: 'JainFirst.Unconditional.PuncturedLevels.puncturedMapClause' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.puncturedMapClause

/--
info: 'JainFirst.Unconditional.PuncturedLevels.stripCoord_avoid_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.stripCoord_avoid_iff

/--
info: 'JainFirst.Unconditional.PuncturedLevels.notMem_buildingLocus_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.notMem_buildingLocus_iff

/--
info: 'JainFirst.Unconditional.PuncturedLevels.stripCoord_avoid_buildingLocus_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.stripCoord_avoid_buildingLocus_iff

/--
info: 'JainFirst.Unconditional.PuncturedLevels.isOpen_nodeFree' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.isOpen_nodeFree

/--
info: 'JainFirst.Unconditional.PuncturedLevels.smoothBuildingLocus_eq_preimage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.smoothBuildingLocus_eq_preimage

/--
info: 'JainFirst.Unconditional.PuncturedLevels.buildingLocus_subset_main' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.buildingLocus_subset_main

/--
info: 'JainFirst.Unconditional.PuncturedLevels.smoothBuildingLocus_subset_main' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.smoothBuildingLocus_subset_main

/--
info: 'JainFirst.Unconditional.PuncturedLevels.buildingLocus_relOpen' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.buildingLocus_relOpen

/--
info: 'JainFirst.Unconditional.PuncturedLevels.component_map_main' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.component_map_main

/--
info: 'JainFirst.Unconditional.PuncturedLevels.puncturedVertexMapClause' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.puncturedVertexMapClause

/--
info: 'JainFirst.Unconditional.PuncturedLevels.smoothClauseAt_of_allChart' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.smoothClauseAt_of_allChart

/--
info: 'JainFirst.Unconditional.PuncturedLevels.puncturedVertexSmoothClause' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.puncturedVertexSmoothClause

/--
info: 'JainFirst.Unconditional.PuncturedLevels.smoothClauseAt_of_parametrizedConverges' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.smoothClauseAt_of_parametrizedConverges

/--
info: 'JainFirst.Unconditional.PuncturedLevels.principalEquationPassage_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.principalEquationPassage_iff

/--
info: 'JainFirst.Unconditional.PuncturedLevels.exists_memberPassage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.exists_memberPassage

/--
info: 'JainFirst.Unconditional.PuncturedLevels.memberPassage_of_equationPassageAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.memberPassage_of_equationPassageAt

/--
info: 'JainFirst.Unconditional.PuncturedLevels.principalLimit_of_memberPassage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.principalLimit_of_memberPassage

/--
info: 'JainFirst.Unconditional.PuncturedLevels.levelJetsOff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.levelJetsOff

/--
info: 'JainFirst.Unconditional.PuncturedLevels.puncturedPrincipalLevelClauses' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.puncturedPrincipalLevelClauses

/--
info: 'JainFirst.Unconditional.PuncturedLevels.stripCoord_notMem_empty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.stripCoord_notMem_empty

/--
info: 'JainFirst.Unconditional.PuncturedLevels.principalLevel_clauses_of_punctured' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.PuncturedLevels.principalLevel_clauses_of_punctured

public section

open scoped ContDiff Manifold

namespace JainFirst.Unconditional.PuncturedLevels.AuditExamples

open JainFirst.Floer JainFirst.Pairwise JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.PuncturedLevels

section General

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- A: no hypothesis. -/
example : PrincipalJetBridge (M := M) I := principalJetBridge

/-- B (general locus): no hypothesis. -/
example : PuncturedMapClause (M := M) I := puncturedMapClause

/-- B (building vertex): no hypothesis. -/
example : PuncturedVertexMapClause (M := M) I := puncturedVertexMapClause

/-- C (building vertex): no hypothesis. -/
example : PuncturedVertexSmoothClause (M := M) I := puncturedVertexSmoothClause

end General

section Members

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)

/-- D: no hypothesis. -/
example : PuncturedPrincipalLevelClauses G φ a F aL := puncturedPrincipalLevelClauses G φ

/-- Every member has a positive threshold of its member statement: the one of
`principalEquationPassage`. -/
example : ∀ P : OrdinaryStageFamily G φ a F aL, ∃ δ > 0, MemberPassage G φ a F aL P δ :=
  exists_memberPassage G φ

/-- The `Z = ∅` re-proof has exactly the type of `EquationPassage.principalLevel_clauses`. -/
example (P : OrdinaryStageFamily G φ a F aL) :
    type_of% (JainFirst.Unconditional.EquationPassage.principalLevel_clauses G φ P) :=
  principalLevel_clauses_of_punctured G φ P

end Members

end JainFirst.Unconditional.PuncturedLevels.AuditExamples
