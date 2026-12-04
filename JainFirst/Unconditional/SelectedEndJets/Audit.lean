module

public import JainFirst.Unconditional.SelectedEndJets.Main
public import JainFirst.Unconditional.SelectedEndJets.ConsumerFit

/-!
# Axiom audit of action `mixed-regularity--selected-end-jets`

Every public theorem of `Main.lean` and `ConsumerFit.lean` depends only on the standard axioms
(enforced by `#guard_msgs`). The `example`s confirm that each interface statement of
`Interfaces.lean` is proved with no further hypothesis.
-/

/--
info: 'JainFirst.Unconditional.SelectedEndJets.exists_ray_of_eventually' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedEndJets.exists_ray_of_eventually

/--
info: 'JainFirst.Unconditional.SelectedEndJets.strip_tail_allOrders' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedEndJets.strip_tail_allOrders

/--
info: 'JainFirst.Unconditional.SelectedEndJets.chartEndJets_of_stageWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedEndJets.chartEndJets_of_stageWeight

/--
info: 'JainFirst.Unconditional.SelectedEndJets.pairEndJets_of_heightStage' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedEndJets.pairEndJets_of_heightStage

/--
info: 'JainFirst.Unconditional.SelectedEndJets.memberEndJets_of_stageWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedEndJets.memberEndJets_of_stageWeight

/--
info: 'JainFirst.Unconditional.SelectedEndJets.selectedEndJetsAction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedEndJets.selectedEndJetsAction

/--
info: 'JainFirst.Unconditional.SelectedEndJets.memberEndJets_of_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedEndJets.memberEndJets_of_cap

/--
info: 'JainFirst.Unconditional.SelectedEndJets.endJetsBelowCap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedEndJets.endJetsBelowCap

/--
info: 'JainFirst.Unconditional.SelectedEndJets.endJetsOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedEndJets.endJetsOrder

/--
info: 'JainFirst.Unconditional.SelectedEndJets.selectedEndJets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedEndJets.selectedEndJets

/--
info: 'JainFirst.Unconditional.SelectedEndJets.stageWeight_translationSliceAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedEndJets.stageWeight_translationSliceAt

/--
info: 'JainFirst.Unconditional.SelectedEndJets.chordFlowStraightenedData_hamiltonian_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedEndJets.chordFlowStraightenedData_hamiltonian_zero

/--
info: 'JainFirst.Unconditional.SelectedEndJets.eventually_of_ray' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedEndJets.eventually_of_ray

/--
info: 'JainFirst.Unconditional.SelectedEndJets.chartEndJets_readoutJets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedEndJets.chartEndJets_readoutJets

/--
info: 'JainFirst.Unconditional.SelectedEndJets.chartEndJets_centeredJets' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedEndJets.chartEndJets_centeredJets

/--
info: 'JainFirst.Unconditional.SelectedEndJets.stageWeight_endJets_consumerForms' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedEndJets.stageWeight_endJets_consumerForms

namespace JainFirst.Unconditional.SelectedEndJets.AuditCheck

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedEndJets

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- The action: every member, every retained weight, every stage `s ≠ ∅`. -/
example : SelectedEndJetsAction G φ := selectedEndJetsAction G φ

/-- From the cap. -/
example : EndJetsBelowCap G φ := endJetsBelowCap G φ

/-- The order of choices. -/
example : EndJetsOrder G φ := endJetsOrder G φ

/-- A member with its retained weight, at one stage `s ≠ ∅` and one chord pair. -/
example (a : Dart E → Vec3) {εL : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
    (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ a F aL) (δ : ℝ)
    (hw : StageWeight G φ P δ) (s : Finset E) (hs : s ≠ ∅)
    (i o : mixedStageChord G (P.data s) s) : PairEndJets G φ P δ s i o :=
  memberEndJets_of_stageWeight G φ P hw s hs i o

/-- Every cap of the axes and every weight below it, for every member over the axes. -/
example (a : Dart E → Vec3) (ε : ℝ) (hcap : HeightWeightCap G φ a ε) (δ : ℝ) (hδ : 0 < δ)
    (hδε : δ < ε) {εL : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
    (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ a F aL) :
    MemberEndJets G φ P δ :=
  memberEndJets_of_cap G φ hcap hδ hδε P

/-- Every weight below the cap of generic axes, for every member over the axes. -/
example (a : Dart E → Vec3) (ha : GenericHeightAxes G φ a) :
    ∃ ε : ℝ, HeightWeightCap G φ a ε ∧ ∀ δ : ℝ, 0 < δ → δ < ε →
      ∀ {εL : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
        (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ a F aL),
        MemberEndJets G φ P δ := by
  obtain ⟨ε, hcap, h⟩ := endJetsBelowCap G φ a ha
  exact ⟨ε, hcap, fun δ hδ hδε {εL} F aL P ↦ (h δ hδ hδε F aL P).2⟩

end JainFirst.Unconditional.SelectedEndJets.AuditCheck
