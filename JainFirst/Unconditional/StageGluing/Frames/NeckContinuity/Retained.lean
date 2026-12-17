module

public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Interfaces

/-!
# The neck-continuous retained choice, parameterized by the existence theorem

`retainedFramesOf G φ hEx hw u v` is a choice from the frozen existential
`ExistsNeckContinuousRetainedFrames G φ`, given as the argument `hEx`.
`retainedFramesOf_neckContinuous` is its specification. Same binders as `Frames.retainedFrames`
(`Frames/Main.lean`).

The re-choice is made in `Frames/Main.lean` (this file does not import it):

* the body of `retainedFrames` is
  `retainedFramesOf G φ (NeckContinuity.existsNeckContinuousRetainedFrames G φ) hw u v`, with the
  existence theorem of `Main.lean`;
* `retainedFrames_neckContinuous : NeckContinuity.NeckContinuousFrames (retainedFrames G φ hw u v)` is
  `retainedFramesOf_neckContinuous G φ _ hw u v`.

Every published consumer uses only the record fields of `retainedFrames`
(`research/agents/stage_gluing/neck_continuity/PLAN.md` §7), so no other source changed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology

namespace JainFirst.Unconditional.StageGluing.Frames.NeckContinuity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Frames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

/-- **The body of `retainedFrames`** (with `hEx := existsNeckContinuousRetainedFrames G φ`). One
retained family of the broken pair `(u, v)`, chosen among the neck-continuous ones provided by `hEx`. -/
def retainedFramesOf {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (hEx : ExistsNeckContinuousRetainedFrames G φ)
    {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) :
    RetainedFrames G φ hw u v :=
  Classical.choose (hEx hw u v)

/-- **Its specification**: the chosen retained family is neck-continuous. -/
theorem retainedFramesOf_neckContinuous {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (hEx : ExistsNeckContinuousRetainedFrames G φ)
    {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) :
    NeckContinuousFrames (retainedFramesOf G φ hEx hw u v) :=
  Classical.choose_spec (hEx hw u v)

/-- The record-field consequences of `Frames/Retained.lean` apply to the new choice unchanged, e.g.
one source radius and one constant for the nonlinear remainder estimate at every neck length. -/
theorem retainedFramesOf_remainderEstimate {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) (hEx : ExistsNeckContinuousRetainedFrames G φ)
    {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) :
    ∃ ρ > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ (R : ℝ) (hR : (retainedFramesOf G φ hEx hw u v).frames.start ≤ R),
        Nonlinear.RemainderEstimateAt G φ ((retainedFramesOf G φ hEx hw u v).restored R hR) ρ K :=
  (retainedFramesOf G φ hEx hw u v).exists_remainderEstimate

end JainFirst.Unconditional.StageGluing.Frames.NeckContinuity
