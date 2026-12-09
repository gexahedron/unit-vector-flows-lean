module

public import JainFirst.Unconditional.DiscFaceIndex.ClassIndexTwo

/-!
# Disc-face index: the frozen statements of packages A and B

The three frozen Props of `DiscFaceIndex/Interfaces.lean`, proved with no further hypothesis:

* `stationaryRetainedIndexZero : StationaryRetainedIndexZero G φ` (package A;
  `StationaryIndexZero.lean`, which also exports the invertibility `stationaryRetainedInvertible`
  and bijectivity `stationaryRetainedBijective` of the retained full derivative);
* `lowerDiscFaceClassIndexTwo : LowerDiscFaceClassIndexTwo G φ`,
  `upperDiscFaceClassIndexTwo : UpperDiscFaceClassIndexTwo G φ` (package B; `ClassIndexTwo.lean`).

For a supplied family of smoothings at one face, the frozen target `DiscFaceIndexFor` follows from
the frozen class input `LowerDiscFaceSmoothingClass` / `UpperDiscFaceSmoothingClass`
(`discFaceIndexFor_of_lowerSmoothingClass`, `discFaceIndexFor_of_upperSmoothingClass`). That class
input is not supplied by any proved node; it is not assumed anywhere else here.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscFaceIndex

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E

local instance discFaceIndexMainExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- **Package A: `StationaryRetainedIndexZero`.** Every stationary strip of every stage `s ≠ ∅` of
every member, with its weight, has retained full index zero. -/
theorem stationaryRetainedIndexZero : StationaryRetainedIndexZero G φ := by
  intro axes εL F aL P δ hw s hs i o u hu
  exact stationaryRetainedIndex_eq_zero G φ axes F aL P δ hw s hs i o u hu

/-- **Package B: `LowerDiscFaceClassIndexTwo`.** -/
theorem lowerDiscFaceClassIndexTwo : LowerDiscFaceClassIndexTwo G φ := by
  intro axes εL F aL P δ hw s hs z a g hg
  exact selectedSection_index_eq_two_of_lowerClass G φ axes F aL P δ hw s hs z a g hg

/-- **Package B: `UpperDiscFaceClassIndexTwo`.** -/
theorem upperDiscFaceClassIndexTwo : UpperDiscFaceClassIndexTwo G φ := by
  intro axes εL F aL P δ hw s hs z a g hg
  exact selectedSection_index_eq_two_of_upperClass G φ axes F aL P δ hw s hs z a g hg

/-- **Supplied family, lower face.** If every member of a supplied family of same-ended strips at
a lower face has the stationary class plus the class of the attached vertex disc
(`LowerDiscFaceSmoothingClass`), then every member has retained full index two. -/
theorem discFaceIndexFor_of_lowerSmoothingClass {axes : Dt → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ) {s : Finset E}
    (hs : s ≠ ∅) {z : mixedStageChord G (P.data s) s} {T : Type}
    (smoothing : T → Strip (P.data s) z z) (a : LowerFaceFibre G φ z)
    (h : LowerDiscFaceSmoothingClass G φ smoothing a) :
    DiscFaceIndexFor G φ P hw hs smoothing :=
  fun t ↦ lowerDiscFaceClassIndexTwo G φ axes F aL P δ hw s hs z a (smoothing t) (h t)

/-- **Supplied family, upper face.** -/
theorem discFaceIndexFor_of_upperSmoothingClass {axes : Dt → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ) {s : Finset E}
    (hs : s ≠ ∅) {z : mixedStageChord G (P.data s) s} {T : Type}
    (smoothing : T → Strip (P.data s) z z) (a : UpperFaceFibre G φ z)
    (h : UpperDiscFaceSmoothingClass G φ smoothing a) :
    DiscFaceIndexFor G φ P hw hs smoothing :=
  fun t ↦ upperDiscFaceClassIndexTwo G φ axes F aL P δ hw s hs z a (smoothing t) (h t)

end JainFirst.Unconditional.DiscFaceIndex
