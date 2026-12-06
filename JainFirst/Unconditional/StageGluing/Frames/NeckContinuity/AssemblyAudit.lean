module

public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Assembly
public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Retained

/-!
# Audit of the neck-continuity assembly (N6) and of the parameterized retained choice

Enforced axiom guards for every public theorem and definition of `Assembly.lean` and `Retained.lean`
(the statements of `Packages.lean` are definitions without proofs), and `example`s:

* the frozen existence statement follows from the four package statements N2–N5 with no further
  hypothesis;
* the planned body of `retainedFrames` (simulated here by `retainedFramesSim`, same binders plus the
  existence theorem as an argument) carries `NeckContinuousFrames` by the specification lemma, with no
  unfolding beyond the definition itself.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageGluing.Frames.NeckContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Frames

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.existsNeckContinuousRetainedFrames_of_packages' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms existsNeckContinuousRetainedFrames_of_packages

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.retainedFramesOf' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedFramesOf

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.retainedFramesOf_neckContinuous' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedFramesOf_neckContinuous

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.retainedFramesOf_remainderEstimate' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms retainedFramesOf_remainderEstimate

section Examples

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- N6: the four package statements alone give the frozen existence statement. -/
example (hN2 : ExistsSplicedFormulaFamily G φ) (hN3 : OriginalConstructionContinuous G φ)
    (hN4 : SplicedMatricesContinuous G φ) (hN5 : SplicedJetsContinuous G φ) :
    ExistsNeckContinuousRetainedFrames G φ :=
  existsNeckContinuousRetainedFrames_of_packages G φ hN2 hN3 hN4 hN5

/-- Simulation of the planned body of `retainedFrames` (`Frames/Main.lean:90`, same binders; the
closed existence theorem is an argument here). -/
private def retainedFramesSim (hEx : ExistsNeckContinuousRetainedFrames G φ)
    {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) :
    RetainedFrames G φ hw u v :=
  retainedFramesOf G φ hEx hw u v

/-- The planned theorem `retainedFrames_neckContinuous`, proved by the specification lemma. -/
example (hEx : ExistsNeckContinuousRetainedFrames G φ)
    {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) :
    NeckContinuousFrames (retainedFramesSim G φ hEx hw u v) :=
  retainedFramesOf_neckContinuous G φ hEx hw u v

end Examples

end JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
