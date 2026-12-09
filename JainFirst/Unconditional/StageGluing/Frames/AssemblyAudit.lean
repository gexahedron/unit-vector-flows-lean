module

public import JainFirst.Unconditional.StageGluing.Frames.Assembly

/-!
# Audit of the frame statements and assembly

Enforced axiom checks for every proved declaration of `Frames/Interfaces.lean` and
`Frames/Assembly.lean`, and `example`s showing that the frozen package statement
`Nonlinear.UniformPreglueJets` and the action `Nonlinear.FramedRestoredPreglueExists` follow
from the package statements with no further hypothesis.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageGluing.Frames

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.eventually_exists_originalConstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.eventually_exists_originalConstruction

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.exists_stageAxes' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.exists_stageAxes

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.uniformFramedCoefficientSections_of_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.uniformFramedCoefficientSections_of_retained

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.uniformPreglueFrames_of_packages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.uniformPreglueFrames_of_packages

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.PreglueFrameFamily.eventually_jet_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.PreglueFrameFamily.eventually_jet_le

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.uniformPreglueJets_of_frames' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.uniformPreglueJets_of_frames

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.uniformPreglueJets_of_packages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.uniformPreglueJets_of_packages

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.framedRestoredPreglueExists_of_framePackages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.framedRestoredPreglueExists_of_framePackages

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.PreglueFrameFamily.exists_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.PreglueFrameFamily.exists_retained

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.framedRestoredPreglueExists_of_retained' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.framedRestoredPreglueExists_of_retained

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.stripFrameJetBound_of_completedSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.stripFrameJetBound_of_completedSection

/-- The frozen jet package from N0a and N0b, with no further hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hNeck : UniformPreglueNeckControl G φ) (hFixed : FixedStripFrames G φ)
    (hSplice : SplicedPreglueFrames G φ) : Nonlinear.UniformPreglueJets G φ :=
  uniformPreglueJets_of_packages G φ hNeck hFixed hSplice

/-- The action from N0a, N0b and the frozen section package, with no further hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hNeck : UniformPreglueNeckControl G φ) (hFixed : FixedStripFrames G φ)
    (hSplice : SplicedPreglueFrames G φ)
    (hSections : Nonlinear.UniformFramedCoefficientSections G φ) :
    Nonlinear.FramedRestoredPreglueExists G φ :=
  framedRestoredPreglueExists_of_framePackages G φ hNeck hFixed hSplice hSections

end JainFirst.Unconditional.StageGluing.Frames
