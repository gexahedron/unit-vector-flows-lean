module

public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness
public import JainFirst.Unconditional.OrdinaryStage.Transport

/-!
# Axiom audit of package C of node `ordinary-stage-data` (transport and finiteness)

Every public theorem of `ChordFiniteness.lean` and `Transport.lean` depends only on the three
standard axioms. `chordFiniteness` discharges `ChordFiniteness G φ a F aL` outright; the two
transport theorems are implications from `RoundBoundaryData G φ a F aL`, which is their hypothesis
(proved by package B). The `example`s below confirm that the theorems have exactly the interface
statements of `Interfaces.lean`.
-/

namespace JainFirst.Unconditional.OrdinaryStage.TransportAuditCheck

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Unconditional.OrdinaryStage

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)

example : ChordFiniteness G φ a F aL := chordFiniteness G φ a F aL

example : RoundBoundaryData G φ a F aL → TransportedBoundaryData G φ a F aL :=
  transportedBoundaryData_of_round G φ a F aL

example : RoundBoundaryData G φ a F aL → InitialFrameTransportedBoundaryData G φ a F aL :=
  initialFrameTransportedBoundaryData_of_round G φ a F aL

end JainFirst.Unconditional.OrdinaryStage.TransportAuditCheck

/--
info: 'JainFirst.Unconditional.OrdinaryStage.finite_localNativeChords' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.finite_localNativeChords

/--
info: 'JainFirst.Unconditional.OrdinaryStage.finite_chords_base' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.finite_chords_base

/--
info: 'JainFirst.Unconditional.OrdinaryStage.finite_chords_height' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.finite_chords_height

/--
info: 'JainFirst.Unconditional.OrdinaryStage.isEmpty_chords_final' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.isEmpty_chords_final

/--
info: 'JainFirst.Unconditional.OrdinaryStage.chordFiniteness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.chordFiniteness

/--
info: 'JainFirst.Unconditional.OrdinaryStage.chordFinalFrame_zero_of_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.chordFinalFrame_zero_of_round

/--
info: 'JainFirst.Unconditional.OrdinaryStage.chordFinalFrame_one_of_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.chordFinalFrame_one_of_round

/--
info: 'JainFirst.Unconditional.OrdinaryStage.freezeSmooth_eq_of_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.freezeSmooth_eq_of_round

/--
info: 'JainFirst.Unconditional.OrdinaryStage.chordFlowStraightened_zero_of_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.chordFlowStraightened_zero_of_round

/--
info: 'JainFirst.Unconditional.OrdinaryStage.chordFlowStraightened_one_of_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.chordFlowStraightened_one_of_round

/--
info: 'JainFirst.Unconditional.OrdinaryStage.transportedBoundaryData_of_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.transportedBoundaryData_of_round

/--
info: 'JainFirst.Unconditional.OrdinaryStage.initialFrameTransportedBoundaryData_of_round' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.initialFrameTransportedBoundaryData_of_round
