module

public import JainFirst.Unconditional.OrdinaryStage.Selection
public import JainFirst.Unconditional.OrdinaryStage.BaseStage
public import JainFirst.Unconditional.OrdinaryStage.RoundBoundary
public import JainFirst.Unconditional.OrdinaryStage.Transport
public import JainFirst.Unconditional.OrdinaryStage.ChordFiniteness

/-!
# Ordinary stage data: the four actions together

Blueprint node `ordinary-stage-data` and its actions `--round-boundary-data`,
`--transported-boundary-data`, `--chord-finiteness`, for the class `OrdinaryStageFamily G φ a F aL`
of `Interfaces.lean`.

* `ordinaryStageData` (`Selection.lean`): generic height axes exist, and for every generic axis
  family and every local packet the class is nonempty.
* `exists_genericHeightAxes_forall_packet_nonempty`: the same as one existence statement, in the
  order in which a proof has to select: the axes first, then any local packet (so the local
  selector may be run with a cap computed from the axes), then a member.
* `roundBoundaryData` (`RoundBoundary.lean`), `transportedBoundaryData`,
  `initialFrameTransportedBoundaryData`, `chordFiniteness` (`ChordFiniteness.lean`): the three
  properties, for every member and every stage.

No member is selected here. The member that proves nonemptiness is round everywhere and is not
claimed regular. The later regular selection has to produce its member inside the class, for
example through `OrdinaryStageFamily.changeInterior`; every statement here then holds for it.
-/

@[expose] public noncomputable section

open Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Unconditional.OrdinaryStage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- **Action `ordinary-stage-data`, as one existence statement.** There is one height axis family,
generic for all stages, such that for every local packet the class of coherent stage families is
nonempty. The axes do not depend on the packet. -/
theorem exists_genericHeightAxes_forall_packet_nonempty (hE : Nonempty E) :
    ∃ a : Dart E → Vec3, GenericHeightAxes G φ a ∧
      ∀ {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
        (aL : JainFirst.Analysis.HilbertParameters), 0 < ε → ε < Real.pi →
        Nonempty (OrdinaryStageFamily G φ a F aL) := by
  obtain ⟨a, ha⟩ := existsGenericHeightAxes G φ
  exact ⟨a, ha, fun {_} F aL hε hπ ↦ ordinaryStageFamilyNonempty G φ hE a ha F aL hε hπ⟩

variable (a : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
  (aL : JainFirst.Analysis.HilbertParameters)

/-- **Action `ordinary-stage-data--transported-boundary-data`** (final-time frame, tex 803–811):
for every member and every stage, the zero-Hamiltonian frame with the lower brane moved to its
time-one image has the pushed-round structure on the image brane and the round structure on the
fixed brane. -/
theorem transportedBoundaryData : TransportedBoundaryData G φ a F aL :=
  transportedBoundaryData_of_round G φ a F aL (roundBoundaryData G φ a F aL)

/-- The same transport in the initial-time frame: the round structure on the fixed lower brane and
the transported round structure on the moved upper brane. -/
theorem initialFrameTransportedBoundaryData : InitialFrameTransportedBoundaryData G φ a F aL :=
  initialFrameTransportedBoundaryData_of_round G φ a F aL (roundBoundaryData G φ a F aL)

end JainFirst.Unconditional.OrdinaryStage

namespace JainFirst.Unconditional.OrdinaryStage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 160000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- **The four actions together.** The class is nonempty, and every member has, at every stage, the
round boundary values, the transported boundary values in both frames, and a finite chord
carrier. -/
theorem ordinaryStageActions :
    OrdinaryStageData G φ ∧
      ∀ (a : Dart E → Vec3) {ε : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily ε)
        (aL : JainFirst.Analysis.HilbertParameters),
        RoundBoundaryData G φ a F aL ∧ TransportedBoundaryData G φ a F aL ∧
          InitialFrameTransportedBoundaryData G φ a F aL ∧ ChordFiniteness G φ a F aL :=
  ⟨ordinaryStageData G φ, fun a {_} F aL ↦
    ⟨roundBoundaryData G φ a F aL, transportedBoundaryData G φ a F aL,
      initialFrameTransportedBoundaryData G φ a F aL, chordFiniteness G φ a F aL⟩⟩

end JainFirst.Unconditional.OrdinaryStage
