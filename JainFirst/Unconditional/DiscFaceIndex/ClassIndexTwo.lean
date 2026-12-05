module

public import JainFirst.Unconditional.DiscFaceIndex.StationaryIndexZero

/-!
# Class ⇒ index two at a disc face (package B of the disc-face index)

At a disc face of a stage `s ≠ ∅` of a member `P` (chord `z`, stationary main
`c₀ = chordStationaryStrip (P.data s) z`, an element `a` of the original Maslov-two evaluation
fibre at `z(0)` on the vertex brane or at `z(1)` on the stage brane), every actual strip
`g : Strip (P.data s) z z` whose original class is `class c₀ + disc(a)` has retained full index two:

* relative index (`nativeSelectedStage_chart_index_sub_eq_maslov`,
  `Pairwise/NativeSelectedStageRelativeIndex.lean:51`, node `local-index-gluing--proper-stage`):
  `ind g − ind c₀ = Maslov(closed difference of g and c₀)`;
* the closed difference is the literal disc class relabelled into the stage family
  (`mixedStageClosedStripDifference_val_eq_native`, `mixedStagePairClassMap_disc_lower/upper`),
  whose Maslov number is the ordinary relative Maslov number of the disc
  (`mixedStageClosedDeterminantMaslov_disc`), which is `2` by the fibre's subtype condition;
* `ind c₀ = 0` (package A, `stationaryRetainedIndex_eq_zero`).

No energy, regularity or gluing input.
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
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Dt" => Dart E
local notation "𝔛" => TopCat.of (Dart E → UnitSphere)
local notation "K" s:max => stripLabels G.vertexConstraint (edgeStage s)

local instance classIndexTwoExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- At a lower face: the closed difference of `g` and the stationary main is the vertex disc. -/
theorem mixedStageClosedStripDifference_eq_lowerDisc {A : StripData (sphereProductForm (Dart E))}
    {s : Finset E} {z : mixedStageChord G A s} (a : LowerFaceFibre G φ z) (g : Strip A z z)
    (hg : g.polygonClass = (chordStationaryStrip A z).polygonClass +
      PolygonClass.disc (X := 𝔛) (K s) false a.1.val) :
    mixedStageClosedStripDifference G g (chordStationaryStrip A z) =
      ⟨PolygonClass.disc (X := 𝔛) (mixedStageLabels G) none a.1.val,
        PolygonClass.boundary_disc (X := 𝔛) (mixedStageLabels G) none a.1.val⟩ := by
  apply Subtype.ext
  refine (mixedStageClosedStripDifference_val_eq_native G g _).trans ?_
  rw [hg, add_sub_cancel_left]
  exact mixedStagePairClassMap_disc_lower G s a.1.val

/-- At an upper face: the closed difference of `g` and the stationary main is the stage disc. -/
theorem mixedStageClosedStripDifference_eq_upperDisc {A : StripData (sphereProductForm (Dart E))}
    {s : Finset E} {z : mixedStageChord G A s} (a : UpperFaceFibre G φ z) (g : Strip A z z)
    (hg : g.polygonClass = (chordStationaryStrip A z).polygonClass +
      PolygonClass.disc (X := 𝔛) (K s) true a.1.val) :
    mixedStageClosedStripDifference G g (chordStationaryStrip A z) =
      ⟨PolygonClass.disc (X := 𝔛) (mixedStageLabels G) (some s) a.1.val,
        PolygonClass.boundary_disc (X := 𝔛) (mixedStageLabels G) (some s) a.1.val⟩ := by
  apply Subtype.ext
  refine (mixedStageClosedStripDifference_val_eq_native G g _).trans ?_
  rw [hg, add_sub_cancel_left]
  exact mixedStagePairClassMap_disc_upper G s a.1.val

/-- At a lower face the native Maslov number of the closed difference is two. -/
theorem mixedStageClosedDeterminantMaslov_lowerFace {A : StripData (sphereProductForm (Dart E))}
    {s : Finset E} {z : mixedStageChord G A s} (a : LowerFaceFibre G φ z) (g : Strip A z z)
    (hg : g.polygonClass = (chordStationaryStrip A z).polygonClass +
      PolygonClass.disc (X := 𝔛) (K s) false a.1.val) :
    mixedStageClosedDeterminantMaslov G φ
      (mixedStageClosedStripDifference G g (chordStationaryStrip A z)) = 2 := by
  rw [mixedStageClosedStripDifference_eq_lowerDisc G φ a g hg]
  exact (mixedStageClosedDeterminantMaslov_disc G φ none a.1.val).trans a.1.property

/-- At an upper face the native Maslov number of the closed difference is two. -/
theorem mixedStageClosedDeterminantMaslov_upperFace {A : StripData (sphereProductForm (Dart E))}
    {s : Finset E} {z : mixedStageChord G A s} (a : UpperFaceFibre G φ z) (g : Strip A z z)
    (hg : g.polygonClass = (chordStationaryStrip A z).polygonClass +
      PolygonClass.disc (X := 𝔛) (K s) true a.1.val) :
    mixedStageClosedDeterminantMaslov G φ
      (mixedStageClosedStripDifference G g (chordStationaryStrip A z)) = 2 := by
  rw [mixedStageClosedStripDifference_eq_upperDisc G φ a g hg]
  exact (mixedStageClosedDeterminantMaslov_disc G φ (some s) a.1.val).trans a.1.property

/-- **Package B, lower side.** At a lower disc face of a stage `s ≠ ∅` of a member, every actual
same-ended strip whose original class is the stationary class plus the vertex-disc class has
retained full index two. -/
theorem selectedSection_index_eq_two_of_lowerClass (axes : Dt → Vec3) {εL : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily εL) (aL : JainFirst.Analysis.HilbertParameters)
    (P : OrdinaryStageFamily G φ axes F aL) (δ : ℝ) (hw : StageWeight G φ P δ) (s : Finset E)
    (hs : s ≠ ∅) (z : mixedStageChord G (P.data s) s) (a : LowerFaceFibre G φ z)
    (g : Strip (P.data s) z z)
    (hg : g.polygonClass = (chordStationaryStrip (P.data s) z).polygonClass +
      PolygonClass.disc (X := 𝔛) (K s) false a.1.val) :
    (fderiv ℝ (selectedSection G φ P hw hs g).chart.sectionMap 0).index = 2 := by
  have hRel := (nativeSelectedStage_chart_index_sub_eq_maslov G φ P hw hs g
    (chordStationaryStrip (P.data s) z)).trans
      (mixedStageClosedDeterminantMaslov_lowerFace G φ a g hg)
  rw [stationaryRetainedIndex_eq_zero G φ axes F aL P δ hw s hs z z _
    (chordStationaryStrip_not_nonstationary G z), sub_zero] at hRel
  exact hRel

/-- **Package B, upper side.** At an upper disc face of a stage `s ≠ ∅` of a member, every actual
same-ended strip whose original class is the stationary class plus the stage-disc class has
retained full index two. -/
theorem selectedSection_index_eq_two_of_upperClass (axes : Dt → Vec3) {εL : ℝ}
    (F : TrineAmbient.TrineKleinHilbertHeightFamily εL) (aL : JainFirst.Analysis.HilbertParameters)
    (P : OrdinaryStageFamily G φ axes F aL) (δ : ℝ) (hw : StageWeight G φ P δ) (s : Finset E)
    (hs : s ≠ ∅) (z : mixedStageChord G (P.data s) s) (a : UpperFaceFibre G φ z)
    (g : Strip (P.data s) z z)
    (hg : g.polygonClass = (chordStationaryStrip (P.data s) z).polygonClass +
      PolygonClass.disc (X := 𝔛) (K s) true a.1.val) :
    (fderiv ℝ (selectedSection G φ P hw hs g).chart.sectionMap 0).index = 2 := by
  have hRel := (nativeSelectedStage_chart_index_sub_eq_maslov G φ P hw hs g
    (chordStationaryStrip (P.data s) z)).trans
      (mixedStageClosedDeterminantMaslov_upperFace G φ a g hg)
  rw [stationaryRetainedIndex_eq_zero G φ axes F aL P δ hw s hs z z _
    (chordStationaryStrip_not_nonstationary G z), sub_zero] at hRel
  exact hRel

end JainFirst.Unconditional.DiscFaceIndex
