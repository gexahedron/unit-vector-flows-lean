module

public import JainFirst.Unconditional.StageGluing.Nonlinear.Main
public import JainFirst.Unconditional.StageGluing.Nonlinear.ConsumerFit

/-!
# Audit of the selected-stage nonlinear remainder estimate

Enforced axiom checks of the action and its consequences, and examples showing that the action is
proved with no hypothesis beyond the graph data.
-/

namespace JainFirst.Unconditional.StageGluing.Nonlinear

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.framedRemainderEstimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms framedRemainderEstimate

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.framedFibreLipschitz' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms framedFibreLipschitz

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.uniformlyFramed_self' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniformlyFramed_self

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.exists_remainderEstimateAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_remainderEstimateAt

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.nonlinearEstimatesProperStage_of_framedExists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonlinearEstimatesProperStage_of_framedExists

/-- info: 'JainFirst.Unconditional.StageGluing.Nonlinear.exists_zero_of_remainderEstimateAt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms exists_zero_of_remainderEstimateAt

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : FramedRemainderEstimate G φ :=
  framedRemainderEstimate G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : FramedFibreLipschitz G φ :=
  framedFibreLipschitz G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) (h : FramedRestoredPreglueExists G φ) :
    NonlinearEstimatesProperStage G φ :=
  nonlinearEstimatesProperStage_of_framedExists G φ h

end JainFirst.Unconditional.StageGluing.Nonlinear
