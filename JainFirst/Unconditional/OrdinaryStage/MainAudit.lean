module

public import JainFirst.Unconditional.OrdinaryStage.Main

/-!
# Axiom audit of the assembly of node `ordinary-stage-data`

The four action statements of `Interfaces.lean` and the theorems of `Main.lean` depend only on the
three standard axioms. The `example`s confirm that each action is proved with exactly its interface
statement and no further hypothesis.
-/

/--
info: 'JainFirst.Unconditional.OrdinaryStage.ordinaryStageData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.ordinaryStageData

/--
info: 'JainFirst.Unconditional.OrdinaryStage.exists_genericHeightAxes_forall_packet_nonempty' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.exists_genericHeightAxes_forall_packet_nonempty

/--
info: 'JainFirst.Unconditional.OrdinaryStage.roundBoundaryData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.roundBoundaryData

/--
info: 'JainFirst.Unconditional.OrdinaryStage.transportedBoundaryData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.transportedBoundaryData

/--
info: 'JainFirst.Unconditional.OrdinaryStage.initialFrameTransportedBoundaryData' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.initialFrameTransportedBoundaryData

/--
info: 'JainFirst.Unconditional.OrdinaryStage.chordFiniteness' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.chordFiniteness

/--
info: 'JainFirst.Unconditional.OrdinaryStage.ordinaryStageActions' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.OrdinaryStage.ordinaryStageActions

namespace JainFirst.Unconditional.OrdinaryStage.MainAuditCheck

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.Unconditional.OrdinaryStage

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v) (a : Dart E → Vec3) {ε : ℝ}
  (F : TrineAmbient.TrineKleinHilbertHeightFamily ε) (aL : JainFirst.Analysis.HilbertParameters)

example : OrdinaryStageData G φ := ordinaryStageData G φ

example : RoundBoundaryData G φ a F aL := roundBoundaryData G φ a F aL

example : TransportedBoundaryData G φ a F aL := transportedBoundaryData G φ a F aL

example : ChordFiniteness G φ a F aL := chordFiniteness G φ a F aL

end JainFirst.Unconditional.OrdinaryStage.MainAuditCheck
