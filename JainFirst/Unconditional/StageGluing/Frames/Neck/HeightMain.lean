module

public import JainFirst.Unconditional.StageGluing.Frames.Neck.HeightNeck
public import JainFirst.Unconditional.StageGluing.Frames.Neck.HeightStrips

/-!
# N0a at height stages: the two stage statements

The height-stage halves (`s ≠ ∅`) of the frozen package statements
`UniformPreglueNeckControl` and `FixedStripFrames` (`Frames/Interfaces.lean`): the stage hypothesis
`s ≠ ∅` follows the binder `(s : Finset E)`, the rest is verbatim. The base stage `s = ∅` is the
other half (`Neck/Base*.lean`); the two are combined by `by_cases hs : s = ∅`.

* `neckControl_height`: `preglueNeckControl_of_height` (`Neck/HeightNeck.lean`).
* `fixedStripFrames_height`: `fixedStripFrame_of_height` (`Neck/HeightStrips.lean`).
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Unconditional.StageGluing.Frames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- **N0a, neck control, height stages.** `UniformPreglueNeckControl` at every stage `s ≠ ∅`. -/
theorem neckControl_height {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
      {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ},
      StageWeight G φ P δ →
      ∀ (s : Finset E), s ≠ ∅ →
      ∀ (input middle output : mixedStageChord G (P.data s) s)
        (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
        (a : Dart E → Vec3),
        (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian →
        PreglueNeckControl G φ P s input middle output u v a := by
  intro axes ε F aL P δ hw s hs input middle output u v a hH
  exact preglueNeckControl_of_height G φ P hw hs input middle output u v a hH

/-- **N0a, fixed strip frames, height stages.** `FixedStripFrames` at every stage `s ≠ ∅`. -/
theorem fixedStripFrames_height {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
      {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ},
      StageWeight G φ P δ →
      ∀ (s : Finset E), s ≠ ∅ →
      ∀ (i o : mixedStageChord G (P.data s) s) (w : Strip (P.data s) i o)
        (a : Dart E → Vec3),
        (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian →
        ∃ (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a))
          (Λ : ℝ),
          (∀ d : Dart E, SphereStripCertifiedTails
            (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a) d)
            (T.coords d).matrix) ∧
          StripFrameJetBound G w a T Λ := by
  intro axes ε F aL P δ hw s hs i o w a hH
  exact fixedStripFrame_of_height G φ P hw hs i o w a hH

end JainFirst.Unconditional.StageGluing.Frames
