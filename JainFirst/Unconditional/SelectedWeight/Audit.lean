module

public import JainFirst.Unconditional.SelectedWeight.Main
public import JainFirst.Unconditional.SelectedWeight.ConsumerFit

/-!
# Axiom audit of action `mixed-regularity--selected-weight`

Every public theorem of `EndDecay.lean`, `Spectral.lean`, `Main.lean` and `ConsumerFit.lean`
depends only on the three standard axioms (enforced by `#guard_msgs`). The `example`s confirm that
each proved interface statement holds with no further hypothesis. `BaseStageNativeAdmissible` is
not proved and has no check here.
-/

/--
info: 'JainFirst.Unconditional.SelectedWeight.exists_sameFlow_commonInputTailC1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedWeight.exists_sameFlow_commonInputTailC1

/--
info: 'JainFirst.Unconditional.SelectedWeight.exists_sameFlow_commonOutputTailC1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedWeight.exists_sameFlow_commonOutputTailC1

/--
info: 'JainFirst.Unconditional.SelectedWeight.exists_mixedStageCompatibleCore_memberUniform_C1' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedWeight.exists_mixedStageCompatibleCore_memberUniform_C1

/--
info: 'JainFirst.Unconditional.SelectedWeight.endSpectralRealization_of_roundEnds' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedWeight.endSpectralRealization_of_roundEnds

/--
info: 'JainFirst.Unconditional.SelectedWeight.exists_reference_spectralCap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedWeight.exists_reference_spectralCap

/--
info: 'JainFirst.Unconditional.SelectedWeight.stage_trichotomy' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedWeight.stage_trichotomy

/--
info: 'JainFirst.Unconditional.SelectedWeight.heightWeightCap_exists' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedWeight.heightWeightCap_exists

/--
info: 'JainFirst.Unconditional.SelectedWeight.heightSelectedWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedWeight.heightSelectedWeight

/--
info: 'JainFirst.Unconditional.SelectedWeight.finalStageChordless' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedWeight.finalStageChordless

/--
info: 'JainFirst.Unconditional.SelectedWeight.stageWeight_of_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedWeight.stageWeight_of_cap

/--
info: 'JainFirst.Unconditional.SelectedWeight.selectedWeightOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedWeight.selectedWeightOrder

/--
info: 'JainFirst.Unconditional.SelectedWeight.selectedWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedWeight.selectedWeight

/--
info: 'JainFirst.Unconditional.SelectedWeight.stageWeight_fredholmAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedWeight.stageWeight_fredholmAt

/--
info: 'JainFirst.Unconditional.SelectedWeight.stageWeight_endDecay' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedWeight.stageWeight_endDecay

namespace JainFirst.Unconditional.SelectedWeight.AuditCheck

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

example : HeightSelectedWeight G φ := heightSelectedWeight G φ

example : FinalStageChordless G φ := finalStageChordless G φ

example : SelectedWeightOrder G φ := selectedWeightOrder G φ

example : HeightSelectedWeight G φ ∧ FinalStageChordless G φ ∧ SelectedWeightOrder G φ :=
  selectedWeight G φ

example (a : Dart E → Vec3) (ha : GenericHeightAxes G φ a) : ∃ ε : ℝ, HeightWeightCap G φ a ε :=
  heightWeightCap_exists G φ ha

end JainFirst.Unconditional.SelectedWeight.AuditCheck
