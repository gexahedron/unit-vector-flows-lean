module

public import JainFirst.Unconditional.StageGluing.Frames.Neck.Main
public import JainFirst.Unconditional.StageGluing.Frames.Transport.Main
public import JainFirst.Unconditional.StageGluing.Frames.Sections.Retained
public import JainFirst.Unconditional.StageGluing.Frames.Retained
public import JainFirst.Unconditional.StageGluing.Frames.NeckContinuity.Main

/-!
# Uniformly framed restored preglues (action `strip-gluing--stage-uniform-frames`)

`framedRestoredPreglueExists : FramedRestoredPreglueExists G φ`: for every member `P` of the class
of ordinary stage families, its weight `δ`, every stage `s` (the base stage included), every chord
triple and every matching broken pair `(u, v)` of `P(s)` there are auxiliary axes `a` and bounds `Λ`
and `r₀ > 0`, fixed before the neck parameter, such that for all sufficiently large neck lengths the
literal preglue of the pair is the centre of a restored completed equation whose retained frame data
are bounded by `(a, Λ, r₀)`.

The family is retained as the definition `retainedFrames G φ hw u v : RetainedFrames G φ hw u v`
(`Frames/Retained.lean`): axes, certified transports of the two strips, the spliced transport
family of the literal preglues (`PreglueFrameFamily`: jet bound; off the window `|s| ≤ 1` the
translated transport of `u` or `v` times a constant alignment; convergence to the identity on the
window), a tube radius and the restored preglues. Later actions (the uniform right inverse, the
correction) are stated for this one family. It is chosen from the neck-continuous existence theorem
`NeckContinuity.existsNeckContinuousRetainedFrames` (`Frames/NeckContinuity/Main.lean`) through
`NeckContinuity.retainedFramesOf`: a selected witness of the same structure, not claimed equal to an
earlier choice. Its continuity in the neck length is `retainedFrames_neckContinuous`.

Consequences recorded here: `nonlinearEstimatesProperStage` (the nonlinear remainder estimate in
the consumer's order of choices, now with no hypothesis) and `retainedFrames_remainderEstimate`
(one radius and one constant for the whole retained family).

Packages: neck control and fixed strip frames (`Neck/`), the spliced transport family
(`Transport/`), the uniform tube and coefficient section (`Sections/`), assembly `Assembly.lean`.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric MeasureTheory Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.StageGluing.Nonlinear

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **The spliced transport family of every broken pair** (exported statement): axes with the stage
Hamiltonian, certified transports of the two strips and the family `PreglueFrameFamily`. -/
theorem uniformPreglueFrames {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : UniformPreglueFrames G φ :=
  uniformPreglueFrames_of_packages G φ (uniformPreglueNeckControl G φ) (fixedStripFrames G φ)
    (Transport.splicedPreglueFrames G φ)

/-- Rotation transports of the straightened literal preglues with true jet bounded uniformly in the
neck length. -/
theorem uniformPreglueJets {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : UniformPreglueJets G φ :=
  uniformPreglueJets_of_frames G φ (uniformPreglueFrames G φ)

/-- **Action `strip-gluing--stage-uniform-frames`.** Restored preglues with frame bounds fixed
before the neck parameter exist for all sufficiently large neck lengths, for every broken pair of
every stage. -/
theorem framedRestoredPreglueExists {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : FramedRestoredPreglueExists G φ :=
  framedRestoredPreglueExists_of_retained G φ (uniformPreglueNeckControl G φ)
    (fixedStripFrames G φ) (Transport.splicedPreglueFrames G φ)
    (Sections.retainedFramedCoefficientSections G φ)

/-- The retained uniformly framed family of a broken pair exists. -/
theorem nonempty_retainedFrames {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) :
    Nonempty (RetainedFrames G φ hw u v) :=
  nonempty_retainedFrames_of_packages G φ (uniformPreglueFrames G φ)
    (Sections.retainedFramedCoefficientSections G φ) hw u v

/-- **The retained family.** One chosen uniformly framed family of restored preglues of the broken
pair `(u, v)`; the uniform right inverse and the correction are stated for it. It is selected from
the neck-continuous existence theorem `NeckContinuity.existsNeckContinuousRetainedFrames`: a selected
witness of the structure `RetainedFrames`, not claimed equal to an earlier choice; its continuity in
the neck length is `retainedFrames_neckContinuous`. -/
def retainedFrames {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) :
    RetainedFrames G φ hw u v :=
  NeckContinuity.retainedFramesOf G φ (NeckContinuity.existsNeckContinuousRetainedFrames G φ) hw u v

/-- **The retained family is continuous in the neck length** (`NeckContinuity.NeckContinuousFrames`):
on its whole neck ray, the literal preglue and the spliced transport matrices are continuous for the
compact-open topology on the compactified square, both alignments are continuous, and the true first
jets converge uniformly on the closed strip at every neck length. -/
theorem retainedFrames_neckContinuous {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) :
    NeckContinuity.NeckContinuousFrames (retainedFrames G φ hw u v) :=
  NeckContinuity.retainedFramesOf_neckContinuous G φ _ hw u v

/-- **The nonlinear remainder estimate on the retained family**: one source radius and one constant
for every neck length from the start of the family on. -/
theorem retainedFrames_remainderEstimate {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes₀ : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes₀ F aL} {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E}
    {input middle output : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle) :
    ∃ ρ > (0 : ℝ), ∃ K ≥ (0 : ℝ),
      ∀ (R : ℝ) (hR : (retainedFrames G φ hw u v).frames.start ≤ R),
        RemainderEstimateAt G φ ((retainedFrames G φ hw u v).restored R hR) ρ K :=
  (retainedFrames G φ hw u v).exists_remainderEstimate

/-- **The nonlinear remainder estimate in the consumer's order of choices**, with no hypothesis:
frame bounds, radius and constant before the neck parameter; framed restored preglues for all large
neck lengths; the estimate for every one of them. -/
theorem nonlinearEstimatesProperStage {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) : NonlinearEstimatesProperStage G φ :=
  nonlinearEstimatesProperStage_of_framedExists G φ (framedRestoredPreglueExists G φ)

end JainFirst.Unconditional.StageGluing.Frames
