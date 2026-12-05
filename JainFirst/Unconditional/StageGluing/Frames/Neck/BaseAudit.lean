module

public import JainFirst.Unconditional.StageGluing.Frames.Neck.BaseMain

/-!
# Audit of the base-stage halves of N0a

Enforced axiom checks for the two base-stage theorems and the public lemmas of the `Neck/Base*`
modules, and `example`s showing that each base-stage half holds for every member and every stage
satisfying `s = ∅`, with no further hypothesis.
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
set_option synthInstance.maxSize 512

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.neckControl_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.neckControl_base

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.fixedStripFrames_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.fixedStripFrames_base

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.BaseNeck.neckControl_of_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.BaseNeck.neckControl_of_base

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.BaseNeck.fixedStripFrame_of_base' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.BaseNeck.fixedStripFrame_of_base

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.BaseNeck.straightened_eq_chart' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.BaseNeck.straightened_eq_chart

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.BaseNeck.exists_baseLocal_neck_fderiv_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.BaseNeck.exists_baseLocal_neck_fderiv_le

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.BaseNeck.norm_fderivWithin_le_of_window' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.BaseNeck.norm_fderivWithin_le_of_window

/-- The base-stage half of the frozen `UniformPreglueNeckControl`, with no further hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
    {δ : ℝ} (hw : StageWeight G φ P δ)
    (input middle output : mixedStageChord G (P.data ∅) ∅)
    (u : Strip (P.data ∅) middle output) (v : Strip (P.data ∅) input middle)
    (a : Dart E → Vec3)
    (hH : (P.data ∅).hamiltonian = (mixedStageRoundData a).hamiltonian) :
    PreglueNeckControl G φ P ∅ input middle output u v a :=
  neckControl_base G φ P hw ∅ rfl input middle output u v a hH

/-- The base-stage half of the frozen `FixedStripFrames`, with no further hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
    {δ : ℝ} (hw : StageWeight G φ P δ)
    (i o : mixedStageChord G (P.data ∅) ∅) (w : Strip (P.data ∅) i o)
    (a : Dart E → Vec3)
    (hH : (P.data ∅).hamiltonian = (mixedStageRoundData a).hamiltonian) :
    ∃ (T : StripProductTransport
        ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a)) (Λ : ℝ),
      (∀ d : Dart E, SphereStripCertifiedTails
        (stripSphereCoordinate
          ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a) d)
        (T.coords d).matrix) ∧
      StripFrameJetBound G w a T Λ :=
  fixedStripFrames_base G φ P hw ∅ rfl i o w a hH

/-- Shape check for the coordinator: the base half and any height half (`s ≠ ∅`, same body) give
the frozen `UniformPreglueNeckControl` by `by_cases hs : s = ∅`. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hHeight : ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
      {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ},
      StageWeight G φ P δ →
      ∀ (s : Finset E), s ≠ ∅ →
      ∀ (input middle output : mixedStageChord G (P.data s) s)
        (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
        (a : Dart E → Vec3),
        (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian →
        PreglueNeckControl G φ P s input middle output u v a) :
    UniformPreglueNeckControl G φ := by
  intro axes ε F aL P δ hw s input middle output u v a hH
  by_cases hs : s = ∅
  · exact neckControl_base G φ P hw s hs input middle output u v a hH
  · exact hHeight P hw s hs input middle output u v a hH

/-- Shape check for the coordinator: the base half and any height half give the frozen
`FixedStripFrames` by `by_cases hs : s = ∅`. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hHeight : ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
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
          StripFrameJetBound G w a T Λ) :
    FixedStripFrames G φ := by
  intro axes ε F aL P δ hw s i o w a hH
  by_cases hs : s = ∅
  · exact fixedStripFrames_base G φ P hw s hs i o w a hH
  · exact hHeight P hw s hs i o w a hH

end JainFirst.Unconditional.StageGluing.Frames
