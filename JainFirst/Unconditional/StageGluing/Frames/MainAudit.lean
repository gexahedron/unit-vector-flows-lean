module

public import JainFirst.Unconditional.StageGluing.Frames.Main

/-!
# Audit of the uniformly framed restored preglues

Enforced axiom checks of the action, the retained family and their consequences, and examples
showing that each statement is proved with no hypothesis beyond the graph data.
-/

namespace JainFirst.Unconditional.StageGluing.Frames

open JainFirst.Unconditional.StageGluing.Nonlinear

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.framedRestoredPreglueExists' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms framedRestoredPreglueExists

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.uniformPreglueFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniformPreglueFrames

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.uniformPreglueJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniformPreglueJets

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.uniformPreglueNeckControl' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms uniformPreglueNeckControl

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.fixedStripFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms fixedStripFrames

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Transport.splicedPreglueFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Transport.splicedPreglueFrames

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.Sections.retainedFramedCoefficientSections' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms Sections.retainedFramedCoefficientSections

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.nonempty_retainedFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonempty_retainedFrames

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.retainedFrames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedFrames

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.retainedFrames_remainderEstimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedFrames_remainderEstimate

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.nonlinearEstimatesProperStage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms nonlinearEstimatesProperStage

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : FramedRestoredPreglueExists G φ :=
  framedRestoredPreglueExists G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : UniformPreglueFrames G φ :=
  uniformPreglueFrames G φ

example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : JainFirst.Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : NonlinearEstimatesProperStage G φ :=
  nonlinearEstimatesProperStage G φ

end JainFirst.Unconditional.StageGluing.Frames
