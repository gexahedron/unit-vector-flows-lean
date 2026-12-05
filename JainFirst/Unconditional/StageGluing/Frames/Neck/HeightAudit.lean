module

public import JainFirst.Unconditional.StageGluing.Frames.Neck.HeightMain

/-!
# Audit of N0a at height stages

Enforced axiom checks for every public theorem of `Neck/HeightNeck.lean`, `Neck/HeightStrips.lean`
and `Neck/HeightMain.lean`, and `example`s showing that the height-stage halves of the frozen
statements `UniformPreglueNeckControl` and `FixedStripFrames` hold with no further hypothesis, and
that with the base-stage halves they give the two frozen statements.
-/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.StageGluing.Frames

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Pairwise.OrdinaryStagePreglue
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.physicalPreglue_of_originalConstruction' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.physicalPreglue_of_originalConstruction

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.chartSymmRaw_contDiffOn' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.chartSymmRaw_contDiffOn

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.exists_chartSymmRaw_fderiv_bound' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.exists_chartSymmRaw_fderiv_bound

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.straightened_eq_chart_symm_of_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.straightened_eq_chart_symm_of_tube

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.straightened_fderivWithin_le_of_tube' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.straightened_fderivWithin_le_of_tube

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.preglueNeck_C1_of_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.preglueNeck_C1_of_height

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.preglueNeck_dist_of_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.preglueNeck_dist_of_height

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.preglueNeckControl_of_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.preglueNeckControl_of_height

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.fixedStripFrame_of_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.fixedStripFrame_of_height

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.neckControl_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.neckControl_height

/-- info: 'JainFirst.Unconditional.StageGluing.Frames.fixedStripFrames_height' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageGluing.Frames.fixedStripFrames_height

/-- The height half of the frozen neck statement, with no further hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (s : Finset E) (hs : s ≠ ∅)
    (input middle output : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
    (a : Dart E → Vec3) (hH : (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian) :
    PreglueNeckControl G φ P s input middle output u v a :=
  neckControl_height G φ P hw s hs input middle output u v a hH

/-- The height half of the frozen fixed-strip statement, with no further hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) (s : Finset E) (hs : s ≠ ∅)
    (i o : mixedStageChord G (P.data s) s) (w : Strip (P.data s) i o)
    (a : Dart E → Vec3) (hH : (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian) :
    ∃ (T : StripProductTransport ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a))
      (Λ : ℝ),
      (∀ d : Dart E, SphereStripCertifiedTails
        (stripSphereCoordinate ((MixedStageCompatibleCoreMap.ofStrip G w).straightened a) d)
        (T.coords d).matrix) ∧
      StripFrameJetBound G w a T Λ :=
  fixedStripFrames_height G φ P hw s hs i o w a hH

/-- With the base-stage half, the frozen `UniformPreglueNeckControl` (the coordinator's
`by_cases hs : s = ∅`). -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hBase : ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
      {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ},
      StageWeight G φ P δ →
      ∀ (s : Finset E), s = ∅ →
      ∀ (input middle output : mixedStageChord G (P.data s) s)
        (u : Strip (P.data s) middle output) (v : Strip (P.data s) input middle)
        (a : Dart E → Vec3),
        (P.data s).hamiltonian = (mixedStageRoundData a).hamiltonian →
        PreglueNeckControl G φ P s input middle output u v a) :
    UniformPreglueNeckControl G φ := by
  intro axes ε F aL P δ hw s input middle output u v a hH
  by_cases hs : s = ∅
  · exact hBase P hw s hs input middle output u v a hH
  · exact neckControl_height G φ P hw s hs input middle output u v a hH

/-- With the base-stage half, the frozen `FixedStripFrames`. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v)
    (hBase : ∀ {axes : Dart E → Vec3} {ε : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily ε}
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
          StripFrameJetBound G w a T Λ) :
    FixedStripFrames G φ := by
  intro axes ε F aL P δ hw s i o w a hH
  by_cases hs : s = ∅
  · exact hBase P hw s hs i o w a hH
  · exact fixedStripFrames_height G φ P hw s hs i o w a hH

end JainFirst.Unconditional.StageGluing.Frames
