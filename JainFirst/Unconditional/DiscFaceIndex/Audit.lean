module

public import JainFirst.Unconditional.DiscFaceIndex.Main

/-!
# Audit of packages A and B of the disc-face index

* Enforced axiom guards (`#guard_msgs`) for every public theorem of `StationaryIndexZero.lean`,
  `ClassIndexTwo.lean` and `Main.lean`: only `propext`, `Classical.choice`, `Quot.sound`.
* `example`s: the three frozen Props of `Interfaces.lean` (unchanged) hold with no hypothesis;
  the exported invertibility and bijectivity of the retained full derivative at a stationary strip;
  the supplied-family target `DiscFaceIndexFor` from the frozen class input.
* Non-vacuity of package A: at every chord of every stage `s ≠ ∅` of every member the actual
  stationary strip `chordStationaryStrip` is stationary, so `StationaryRetainedIndexZero` has
  content there, and its retained full derivative is bijective of index zero.
-/

@[expose] public noncomputable section

open Function TauCeti
open scoped ENNReal

namespace JainFirst.Unconditional.DiscFaceIndex

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

/-! ## Axiom guards -/

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.isInvertible_linearization_of_not_nonstationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.isInvertible_linearization_of_not_nonstationary

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.selectedSection_fderiv_eq_linearization' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.selectedSection_fderiv_eq_linearization

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.stationaryRetainedLinearizationInvertible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.stationaryRetainedLinearizationInvertible

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.stationaryRetainedInvertible' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.stationaryRetainedInvertible

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.stationaryRetainedBijective' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.stationaryRetainedBijective

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.stationaryRetainedIndex_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.stationaryRetainedIndex_eq_zero

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.chordStationaryStrip_not_nonstationary' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.chordStationaryStrip_not_nonstationary

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.mixedStageClosedStripDifference_eq_lowerDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.mixedStageClosedStripDifference_eq_lowerDisc

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.mixedStageClosedStripDifference_eq_upperDisc' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.mixedStageClosedStripDifference_eq_upperDisc

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.mixedStageClosedDeterminantMaslov_lowerFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.mixedStageClosedDeterminantMaslov_lowerFace

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.mixedStageClosedDeterminantMaslov_upperFace' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.mixedStageClosedDeterminantMaslov_upperFace

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.selectedSection_index_eq_two_of_lowerClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.selectedSection_index_eq_two_of_lowerClass

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.selectedSection_index_eq_two_of_upperClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.selectedSection_index_eq_two_of_upperClass

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.stationaryRetainedIndexZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.stationaryRetainedIndexZero

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.lowerDiscFaceClassIndexTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.lowerDiscFaceClassIndexTwo

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.upperDiscFaceClassIndexTwo' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.upperDiscFaceClassIndexTwo

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.discFaceIndexFor_of_lowerSmoothingClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.discFaceIndexFor_of_lowerSmoothingClass

/-- info: 'JainFirst.Unconditional.DiscFaceIndex.discFaceIndexFor_of_upperSmoothingClass' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.DiscFaceIndex.discFaceIndexFor_of_upperSmoothingClass

/-! ## The frozen statements hold with no hypothesis -/

section Examples

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local instance discFaceIndexAuditExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Package A, the frozen Prop. -/
example : StationaryRetainedIndexZero G φ := stationaryRetainedIndexZero G φ

/-- Package B, lower side, the frozen Prop. -/
example : LowerDiscFaceClassIndexTwo G φ := lowerDiscFaceClassIndexTwo G φ

/-- Package B, upper side, the frozen Prop. -/
example : UpperDiscFaceClassIndexTwo G φ := upperDiscFaceClassIndexTwo G φ

/-- Exported invertibility: the retained full derivative at a stationary strip is a continuous
linear equivalence, hence bijective, of index zero. -/
example (axes : Dart E → Vec3) {εL : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
    (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL) (δ : ℝ)
    (hw : StageWeight G φ P δ) (s : Finset E) (hs : s ≠ ∅) (i o : mixedStageChord G (P.data s) s)
    (u : Strip (P.data s) i o) (hu : ¬ u.Nonstationary) :
    (fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0).IsInvertible ∧
      Bijective (fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0) ∧
      (selectedSection G φ P hw hs u).linearization.IsInvertible ∧
      (fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0).index = 0 :=
  ⟨stationaryRetainedInvertible G φ axes F aL P δ hw s hs i o u hu,
    stationaryRetainedBijective G φ axes F aL P δ hw s hs i o u hu,
    stationaryRetainedLinearizationInvertible G φ axes F aL P δ hw s hs i o u hu,
    stationaryRetainedIndexZero G φ axes F aL P δ hw s hs i o u hu⟩

/-- The supplied-family target follows from the frozen class input, on either side. -/
example {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅) {z : mixedStageChord G (P.data s) s}
    {T : Type} (smoothing : T → Strip (P.data s) z z) :
    (∀ a : LowerFaceFibre G φ z, LowerDiscFaceSmoothingClass G φ smoothing a →
      DiscFaceIndexFor G φ P hw hs smoothing) ∧
    (∀ a : UpperFaceFibre G φ z, UpperDiscFaceSmoothingClass G φ smoothing a →
      DiscFaceIndexFor G φ P hw hs smoothing) :=
  ⟨fun a h ↦ discFaceIndexFor_of_lowerSmoothingClass G φ P hw hs smoothing a h,
    fun a h ↦ discFaceIndexFor_of_upperSmoothingClass G φ P hw hs smoothing a h⟩

/-- **Non-vacuity of package A.** At every chord `z` of every stage `s ≠ ∅` of every member, with
its weight, the actual stationary strip at `z` satisfies the hypothesis of
`StationaryRetainedIndexZero`; its retained full derivative is bijective of index zero. -/
example (axes : Dart E → Vec3) {εL : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
    (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ axes F aL) (δ : ℝ)
    (hw : StageWeight G φ P δ) (s : Finset E) (hs : s ≠ ∅) (z : mixedStageChord G (P.data s) s) :
    ∃ u : Strip (P.data s) z z, ¬ u.Nonstationary ∧
      Bijective (fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0) ∧
      (fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0).index = 0 :=
  ⟨chordStationaryStrip (P.data s) z, chordStationaryStrip_not_nonstationary G z,
    stationaryRetainedBijective G φ axes F aL P δ hw s hs z z _
      (chordStationaryStrip_not_nonstationary G z),
    stationaryRetainedIndexZero G φ axes F aL P δ hw s hs z z _
      (chordStationaryStrip_not_nonstationary G z)⟩

end Examples

end JainFirst.Unconditional.DiscFaceIndex
