module

public import JainFirst.Unconditional.StageRegularity.Interfaces
public import JainFirst.Unconditional.StageRegularity.Stationary.ConstantFrame
public import JainFirst.Unconditional.StageRegularity.Stationary.Main

/-!
# Audit of package S (`StationaryRetainedRegular`)

Every public declaration of `Stationary/ConstantFrame.lean` and `Stationary/Main.lean` depends only
on the three standard axioms. The examples show that the statement `StationaryRetainedRegular`
(`Interfaces.lean:145`, unchanged) is proved with no further hypothesis, in its unfolded form for
the retained `selectedSection`, and that together with `RetainedRegular` it covers every strip.
-/

@[expose] public noncomputable section

open Function

namespace JainFirst.Unconditional.StageRegularity

open JainFirst.Floer JainFirst.Pairwise JainFirst.Analysis JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

/-- info: 'JainFirst.Unconditional.StageRegularity.stationary_uniqueDiffOn_closedStrip' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.stationary_uniqueDiffOn_closedStrip

/-- info: 'JainFirst.Unconditional.StageRegularity.stationary_denseRange_stripParameter' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.stationary_denseRange_stripParameter

/-- info: 'JainFirst.Unconditional.StageRegularity.stationary_map_eq_input' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.stationary_map_eq_input

/-- info: 'JainFirst.Unconditional.StageRegularity.stationary_straightened_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.stationary_straightened_eq

/-- info: 'JainFirst.Unconditional.StageRegularity.constantStripProductTransport' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.constantStripProductTransport

/-- info: 'JainFirst.Unconditional.StageRegularity.constantStripProductTransport_matrixMap' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.constantStripProductTransport_matrixMap

/-- info: 'JainFirst.Unconditional.StageRegularity.constantCore_featureMap_eq' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.constantCore_featureMap_eq

/-- info: 'JainFirst.Unconditional.StageRegularity.constantCore_exists_background' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.constantCore_exists_background

/-- info: 'JainFirst.Unconditional.StageRegularity.surjective_linearization_of_not_nonstationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.surjective_linearization_of_not_nonstationary

/-- info: 'JainFirst.Unconditional.StageRegularity.stationaryRetainedRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.stationaryRetainedRegular

/-- info: 'JainFirst.Unconditional.StageRegularity.surjective_selectedSection_of_retainedRegular' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.StageRegularity.surjective_selectedSection_of_retainedRegular

/-- The package statement `StationaryRetainedRegular` holds with no hypothesis. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) : StationaryRetainedRegular G φ :=
  stationaryRetainedRegular G φ

/-- Unfolded: the retained section of every stationary strip of every stage `s ≠ ∅` of every member
has an onto linearization, at every weight of the member. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ) (s : Finset E)
    (hs : s ≠ ∅) (i o : mixedStageChord G (P.data s) s) (u : Strip (P.data s) i o)
    (hu : ¬ u.Nonstationary) :
    Surjective (selectedSection G φ P hw hs u).linearization :=
  stationaryRetainedRegular G φ a F aL P δ hw s hs i o u hu

/-- With `RetainedRegular` (the nonstationary strips of the action), every strip of every stage
`s ≠ ∅` of the member has an onto retained linearization. -/
example {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
    (φ : ∀ v, Fin 3 ≃ G.Incident v) {a : Dart E → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    (h : RetainedRegular G φ P hw) (s : Finset E) (hs : s ≠ ∅)
    (i o : mixedStageChord G (P.data s) s) (u : Strip (P.data s) i o) :
    Surjective (selectedSection G φ P hw hs u).linearization :=
  surjective_selectedSection_of_retainedRegular G φ P hw h s hs i o u

end JainFirst.Unconditional.StageRegularity
