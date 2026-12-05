module

public import JainFirst.Unconditional.StageGluing.Frames.Neck.BaseNeck
public import JainFirst.Unconditional.StageGluing.Frames.Neck.BaseStrips

/-!
# N0a at the base stage: the two halves of the frozen package statements

The frozen N0a statements `UniformPreglueNeckControl` and `FixedStripFrames`
(`Frames/Interfaces.lean`) quantify over every stage `s`. This module proves them at the protected
base stage: the stage hypothesis `s = ∅` stands immediately after the binder `(s : Finset E)`,
the rest of each statement is verbatim the frozen one. The coordinator combines these with the
height-stage halves by `by_cases hs : s = ∅`.

* `neckControl_base` — from `BaseNeck.neckControl_of_base` (vertex-chart form of the literal base
  preglue, uniform local neck estimates, continuity of the vertex charts).
* `fixedStripFrames_base` — from `BaseNeck.fixedStripFrame_of_base` (certified transport and the
  raw tails of the original local factor strips).

Neither uses the weight: the base-stage statements hold for every member.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped ContDiff Manifold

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

/-- **N0a, neck control, base-stage half of `UniformPreglueNeckControl`.** -/
theorem neckControl_base {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
      {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ},
      StageWeight G φ P δ →
      ∀ (s : Finset E), s = ∅ →
      ∀ (input middle output : mixedStageChord G (P.data s) s)
        (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
        (a : Dart E → Vec3),
        (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian →
        PreglueNeckControl G φ P s input middle output u v a := by
  intro axes ε F aL P δ _hw s hs input middle output u v a hH
  subst hs
  exact BaseNeck.neckControl_of_base G φ P input middle output u v a hH

/-- **N0a, fixed strips, base-stage half of `FixedStripFrames`.** -/
theorem fixedStripFrames_base {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
    (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v) :
    ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
      {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ},
      StageWeight G φ P δ →
      ∀ (s : Finset E), s = ∅ →
      ∀ (i o : mixedStageChord G (P.data s) s) (w : Strip (P.data s) i o)
        (a : Dart E → Vec3),
        (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian →
        ∃ (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a))
          (Λ : ℝ),
          (∀ d : Dart E, SphereStripCertifiedTails
            (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a) d)
            (T.coords d).matrix) ∧
          StripFrameJetBound G w a T Λ := by
  intro axes ε F aL P δ _hw s hs i o w a hH
  subst hs
  exact BaseNeck.fixedStripFrame_of_base G φ P i o w a hH

end JainFirst.Unconditional.StageGluing.Frames
