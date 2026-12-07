module

public import JainFirst.Unconditional.DiscFaceIndex.Main
public import JainFirst.Pairwise.NativeOrdinaryCoherentIndexClass
public import JainFirst.Pairwise.MixedStageDiscClassDifference
public import JainFirst.Floer.HamiltonianStationaryClassCore

/-!
# Disc-face index two at the base stage `∅` and on the retained index of every stage

Part (I2) of the lane `disc_face_index/smoothing` (action `local-index-gluing--disc-face-index`).

**The index at `∅`.** The base stage has no selected section; its retained full index is the
index of the full derivative of a retained base product chart at its centre,
`(fderiv ℝ (Q z z g).chart.sectionMap (Q z z g).center).index`, for a choice
`Q : ∀ i o u, RetainedBaseProductChoice G φ F aL P δ i o u` carrying
`hQ : RetainedBaseRelativeEvidence G φ F aL P Q` (Formalized action
`local-index-gluing--base-stage`); it is `retainedIndex G φ F aL P hw Q g`
(`Pairwise/NativeOrdinaryCoherentIndexClass.lean:54`, `retainedIndex_base`). The evidence is
supplied on the one initial choice `Q = retainedBaseProductChoice … hAcc hOff` for every member by
`selectedWeightOrder_with_originalPacket_and_registeredBaseRelativeIndices`, and on any `Q` from the
original packet and the local relative law by `registerRetainedBaseRelativeEvidence`.

**The route, all on the same `Q`.**
* index zero of the stationary strip `c₀ = chordStationaryStrip (P.data ∅) z`:
  `base_index_add_of_polygonClass_add` with source `= u = v = c₀` and `c₀.polygonClass = 0`;
* relative index of `g` against the one-component chain `[c₀]`: the field `hQ.relative` with
  `N = 0`; its closed class is `g.polygonClass − c₀.polygonClass` relabelled into the stage family,
  which by the class of a disc face is the literal disc class, of native Maslov number
  `mixedStageDiscMaslov G φ none/(some ∅) a.1.val = 2` (fibre subtype).

Together with package B (`lowerDiscFaceClassIndexTwo`, `upperDiscFaceClassIndexTwo`) this gives
index two of `retainedIndex` at EVERY stage, `∅` included (`retainedIndex_eq_two_of_*Class`).
The class identity is the explicit hypothesis `hg` on the single strip; no index is assumed.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscFaceIndex

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection
  JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket
  JainFirst.Pairwise.NativeOrdinaryCoherentIndex JainFirst.Pairwise.NativeSelectedStageChain

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "𝔛" => TopCat.of (Dart E → UnitSphere)
local notation "K" s:max => stripLabels G.vertexConstraint (edgeStage s)

local instance smoothingBaseIndexFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Base

variable {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

/-- **Index zero of the stationary strip at `∅`, on the retained charts `Q`.** -/
theorem baseStage_stationary_index_eq_zero
    (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q) (z : mixedStageChord G (P.data ∅) ∅) :
    (fderiv ℝ (Q z z (chordStationaryStrip (P.data ∅) z)).chart.sectionMap
      (Q z z (chordStationaryStrip (P.data ∅) z)).center).index = 0 := by
  have h := base_index_add_of_polygonClass_add G φ F aL P Q hQ
    (chordStationaryStrip (P.data ∅) z) (chordStationaryStrip (P.data ∅) z)
    (chordStationaryStrip (P.data ∅) z)
    (by rw [chordStationaryStrip_polygonClass_zero, add_zero])
  omega

/-- **Relative index at `∅` against the one-component stationary chain.** On the same retained
charts, the index of a same-ended strip minus that of the stationary strip at its chord is the
native Maslov number of their signed class difference. -/
theorem baseStage_index_sub_stationary_eq_maslov
    (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q) (z : mixedStageChord G (P.data ∅) ∅)
    (g : Strip (P.data ∅) z z) :
    (fderiv ℝ (Q z z g).chart.sectionMap (Q z z g).center).index -
        (fderiv ℝ (Q z z (chordStationaryStrip (P.data ∅) z)).chart.sectionMap
          (Q z z (chordStationaryStrip (P.data ∅) z)).center).index =
      mixedStageClosedDeterminantMaslov G φ
        (mixedStageClosedStripDifference G g (chordStationaryStrip (P.data ∅) z)) := by
  have hRel := hQ.relative z z g 0 (fun _ ↦ z) (fun _ ↦ z)
    (fun _ ↦ chordStationaryStrip (P.data ∅) z) rfl (fun i ↦ Fin.elim0 i) rfl
  have hDiff : stageClosedDifference G g (fun _ ↦ z) (fun _ ↦ z)
      (fun _ ↦ chordStationaryStrip (P.data ∅) z) rfl (fun i ↦ Fin.elim0 i) rfl =
      mixedStageClosedStripDifference G g (chordStationaryStrip (P.data ∅) z) := by
    apply Subtype.ext
    refine Eq.trans ?_ (mixedStageClosedStripDifference_val_eq_native G g _).symm
    change mixedStagePairClassMap G ∅
      (g.polygonClass - ∑ _i : Fin (0 + 1), (chordStationaryStrip (P.data ∅) z).polygonClass) = _
    rw [Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero]
  rw [hDiff, Fin.sum_univ_succ, Fin.sum_univ_zero, add_zero] at hRel
  exact hRel

/-- **(I2), lower face at `∅`.** On the retained base charts `Q` with their registered relative
evidence, every same-ended base strip whose original class is the stationary class plus the class
of an attached Maslov-two vertex disc has retained full index two. -/
theorem baseStage_index_eq_two_of_lowerClass
    (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q) (z : mixedStageChord G (P.data ∅) ∅)
    (a : LowerFaceFibre G φ z) (g : Strip (P.data ∅) z z)
    (hg : g.polygonClass = (chordStationaryStrip (P.data ∅) z).polygonClass +
      PolygonClass.disc (X := 𝔛) (K ∅) false a.1.val) :
    (fderiv ℝ (Q z z g).chart.sectionMap (Q z z g).center).index = 2 := by
  have h := baseStage_index_sub_stationary_eq_maslov G φ Q hQ z g
  rw [baseStage_stationary_index_eq_zero G φ Q hQ z, sub_zero,
    mixedStageClosedDeterminantMaslov_lowerFace G φ a g hg] at h
  exact h

/-- **(I2), upper face at `∅`.** The same at an attached Maslov-two disc on the empty-stage
brane. -/
theorem baseStage_index_eq_two_of_upperClass
    (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q) (z : mixedStageChord G (P.data ∅) ∅)
    (a : UpperFaceFibre G φ z) (g : Strip (P.data ∅) z z)
    (hg : g.polygonClass = (chordStationaryStrip (P.data ∅) z).polygonClass +
      PolygonClass.disc (X := 𝔛) (K ∅) true a.1.val) :
    (fderiv ℝ (Q z z g).chart.sectionMap (Q z z g).center).index = 2 := by
  have h := baseStage_index_sub_stationary_eq_maslov G φ Q hQ z g
  rw [baseStage_stationary_index_eq_zero G φ Q hQ z, sub_zero,
    mixedStageClosedDeterminantMaslov_upperFace G φ a g hg] at h
  exact h

omit [DecidableEq V] in
/-- The retained derivative of the selected section at `0` is its linearization. -/
theorem selectedSection_index_eq_linearization_index {s : Finset E} (hw : StageWeight G φ P δ)
    (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o) :
    (fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0).index =
      (selectedSection G φ P hw hs u).linearization.index := by
  have hD : fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0 =
      (selectedSection G φ P hw hs u).linearization :=
    (selectedSection G φ P hw hs u).hasFDerivAt.fderiv
  rw [hD]

/-- **Every stage, lower face.** The retained index `retainedIndex` (selected section for
`s ≠ ∅`, the charts `Q` at `∅`) of every same-ended strip with the class of a lower disc face is
two, at every stage of the member, the empty stage included. -/
theorem retainedIndex_eq_two_of_lowerClass (hw : StageWeight G φ P δ)
    (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q) {s : Finset E}
    (z : mixedStageChord G (P.data s) s) (a : LowerFaceFibre G φ z) (g : Strip (P.data s) z z)
    (hg : g.polygonClass = (chordStationaryStrip (P.data s) z).polygonClass +
      PolygonClass.disc (X := 𝔛) (K s) false a.1.val) :
    retainedIndex G φ F aL P hw Q g = 2 := by
  by_cases hs : s = ∅
  · subst hs
    rw [retainedIndex_base]
    exact baseStage_index_eq_two_of_lowerClass G φ Q hQ z a g hg
  · rw [retainedIndex_proper G φ F aL P hw Q hs,
      ← selectedSection_index_eq_linearization_index G φ hw hs g]
    exact lowerDiscFaceClassIndexTwo G φ axes F aL P δ hw s hs z a g hg

/-- **Every stage, upper face.** -/
theorem retainedIndex_eq_two_of_upperClass (hw : StageWeight G φ P δ)
    (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q) {s : Finset E}
    (z : mixedStageChord G (P.data s) s) (a : UpperFaceFibre G φ z) (g : Strip (P.data s) z z)
    (hg : g.polygonClass = (chordStationaryStrip (P.data s) z).polygonClass +
      PolygonClass.disc (X := 𝔛) (K s) true a.1.val) :
    retainedIndex G φ F aL P hw Q g = 2 := by
  by_cases hs : s = ∅
  · subst hs
    rw [retainedIndex_base]
    exact baseStage_index_eq_two_of_upperClass G φ Q hQ z a g hg
  · rw [retainedIndex_proper G φ F aL P hw Q hs,
      ← selectedSection_index_eq_linearization_index G φ hw hs g]
    exact upperDiscFaceClassIndexTwo G φ axes F aL P δ hw s hs z a g hg

end Base

end JainFirst.Unconditional.DiscFaceIndex
