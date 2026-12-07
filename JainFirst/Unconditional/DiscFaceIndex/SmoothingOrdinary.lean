module

public import JainFirst.Unconditional.DiscClassSurgery.Ordinary
public import JainFirst.Unconditional.DiscFaceIndex.SmoothingBaseIndex

/-!
# Genuine smoothings of an ordinary disc face have retained index two (every stage)

Parts (I1) and (I2) of the lane `disc_face_index/smoothing`, action
`local-index-gluing--disc-face-index` ("Every genuine native smoothing at a required
stationary-main Maslov-two disc face has retained full strip Fredholm index two").

**The notion** (`IsOrdinaryDiscFaceSmoothing a node hε r g`). A face of a member `P` at a stage `s`
is a chord `z` of `P.data s` (the stationary main is `chordStationaryStrip (P.data s) z`), a side and
an element `a` of the original Maslov-two evaluation fibre on that side (`OrdinaryFaceFibre`, the
fibres of `LowerFaceFibre` / `UpperFaceFibre`). A genuine native smoothing of the face at the node
`node` and the scale `ε > 0`, of C⁰-size `r`, is a native strip `g : Strip (P.data s) z z` (a
solution of the Floer equation of the same datum with both full ends the chord `z`) whose map on
the compactified square is uniformly within `r` of the published preglue `ordinaryPreglue a node hε`
(action `face-pregluing`). Its existence is not asserted. Every correction of the preglue of
sup-size `< r` that is a native strip is one.

**The statements.** For a fixed face and node:
* sequence form: strips `g n` approaching the preglues at scales `ε n → 0⁺` eventually have index
  two (`ordinarySmoothing_eventually_index_eq_two`, `s ≠ ∅`; `…_retainedIndex_eq_two`, every stage;
  `baseSmoothing_eventually_index_eq_two`, `s = ∅`);
* neighbourhood form: there are `ε₁ > 0`, `r > 0` (chosen before the scale and the strip) such that
  every genuine smoothing of size `< r` at a scale `ε < ε₁` has index two
  (`ordinaryDiscFaceSmoothingIndexTwo`, `ordinaryDiscFaceSmoothingRetainedIndexTwo`,
  `baseDiscFaceSmoothingIndexTwo`).

**The index.** For `s ≠ ∅`: `(fderiv ℝ (selectedSection G φ P hw hs g).chart.sectionMap 0).index`
(packages A and B, `Main.lean`). For `s = ∅`: the full derivative of the retained base product
chart `Q z z g` at its centre, for `Q` with its registered `RetainedBaseRelativeEvidence`
(`SmoothingBaseIndex.lean`). Both are `retainedIndex G φ F aL P hw Q g`.

**The class** is Agent C's class surgery (`DiscClassSurgery/Ordinary.lean`, every stage, both
sides, no hypothesis). No class identity, index, energy or control is assumed here.
-/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Filter Function Set TauCeti
open scoped BigOperators ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.DiscFaceIndex

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise
  JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
  JainFirst.Unconditional.SelectedSection JainFirst.NativeDiscFacePreglue
  JainFirst.Unconditional.DiscClassSurgery
  JainFirst.Pairwise.NativeBaseStage JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket
  JainFirst.Pairwise.NativeOrdinaryCoherentIndex

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 185000
set_option synthInstance.maxSize 512

local instance smoothingOrdinaryFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section Proper

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}

/-- **Genuine native smoothing of an ordinary disc face.** The native strip `g` (both full ends the
chord `z` of the face) is uniformly within `r`, on the compactified square, of the published
preglue of the face `a` at the node `node` and the scale `ε`. -/
def IsOrdinaryDiscFaceSmoothing {s : Finset E} {z : mixedStageChord G (P.data s) s} {side : Bool}
    (a : OrdinaryFaceFibre G φ P s z side) (node : ℝ) {ε : ℝ} (hε : 0 < ε) (r : ℝ)
    (g : Strip (P.data s) z z) : Prop :=
  ∀ p : ChordInterval × ChordInterval, dist (g.map p) (ordinaryPreglue a node hε p) < r

/-- **The target at one face of a proper stage `s ≠ ∅`.** There are `ε₁ > 0` and `r > 0` such that
every genuine native smoothing of the face of size `< r` at a scale `ε < ε₁` has retained full
index two. -/
def OrdinaryDiscFaceSmoothingIndexTwo {δ : ℝ} (hw : StageWeight G φ P δ) {s : Finset E}
    (hs : s ≠ ∅) {z : mixedStageChord G (P.data s) s} {side : Bool}
    (a : OrdinaryFaceFibre G φ P s z side) (node : ℝ) : Prop :=
  ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₁ →
    ∀ g : Strip (P.data s) z z, IsOrdinaryDiscFaceSmoothing G φ a node hε r g →
      (fderiv ℝ (selectedSection G φ P hw hs g).chart.sectionMap 0).index = 2

/-- **(I1), sequence form.** At a face (either side) of a proper stage `s ≠ ∅`, native strips
approaching the preglues of the face at scales `ε n → 0⁺` eventually have retained full index
two. -/
theorem ordinarySmoothing_eventually_index_eq_two {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) (z : mixedStageChord G (P.data s) s) {side : Bool}
    (a : OrdinaryFaceFibre G φ P s z side) (node : ℝ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (g : ℕ → Strip (P.data s) z z)
    (hclose : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, IsOrdinaryDiscFaceSmoothing G φ a node (hε n) η (g n)) :
    ∀ᶠ n in atTop, (fderiv ℝ (selectedSection G φ P hw hs (g n)).chart.sectionMap 0).index = 2 := by
  cases side
  · filter_upwards [eventually_ordinaryLowerSmoothing_class G φ P s z a node ε hε hε₀ g hclose]
      with n hn
    exact lowerDiscFaceClassIndexTwo G φ axes F aL P δ hw s hs z a (g n) hn
  · filter_upwards [eventually_ordinaryUpperSmoothing_class G φ P s z a node ε hε hε₀ g hclose]
      with n hn
    exact upperDiscFaceClassIndexTwo G φ axes F aL P δ hw s hs z a (g n) hn

/-- **(I1), neighbourhood form: every genuine smoothing has index two.** At every face (either
side, every chord, every fibre element) of a proper stage `s ≠ ∅` and every node. -/
theorem ordinaryDiscFaceSmoothingIndexTwo {δ : ℝ} (hw : StageWeight G φ P δ) {s : Finset E}
    (hs : s ≠ ∅) {z : mixedStageChord G (P.data s) s} {side : Bool}
    (a : OrdinaryFaceFibre G φ P s z side) (node : ℝ) :
    OrdinaryDiscFaceSmoothingIndexTwo G φ hw hs a node := by
  cases side
  · obtain ⟨ε₁, hε₁, r, hr, H⟩ := exists_ordinaryLowerSmoothing_class_nhd G φ P s z a node
    exact ⟨ε₁, hε₁, r, hr, fun ε hε hεlt g hg ↦
      lowerDiscFaceClassIndexTwo G φ axes F aL P δ hw s hs z a g (H ε hε hεlt g hg)⟩
  · obtain ⟨ε₁, hε₁, r, hr, H⟩ := exists_ordinaryUpperSmoothing_class_nhd G φ P s z a node
    exact ⟨ε₁, hε₁, r, hr, fun ε hε hεlt g hg ↦
      upperDiscFaceClassIndexTwo G φ axes F aL P δ hw s hs z a g (H ε hε hεlt g hg)⟩

end Proper

section EveryStage

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}

/-- **The target at one face of every stage, on the retained charts.** There are `ε₁ > 0`, `r > 0`
such that every genuine smoothing of size `< r` at a scale `ε < ε₁` has `retainedIndex = 2`
(selected section for `s ≠ ∅`, the retained base product chart `Q` at `∅`). -/
def OrdinaryDiscFaceSmoothingRetainedIndexTwo (hw : StageWeight G φ P δ)
    (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    {s : Finset E} {z : mixedStageChord G (P.data s) s} {side : Bool}
    (a : OrdinaryFaceFibre G φ P s z side) (node : ℝ) : Prop :=
  ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₁ →
    ∀ g : Strip (P.data s) z z, IsOrdinaryDiscFaceSmoothing G φ a node hε r g →
      retainedIndex G φ F aL P hw Q g = 2

/-- **The target at one face of the base stage `∅`.** Every genuine smoothing of size `< r` at a
scale `ε < ε₁` has index two of the full derivative of its retained base product chart. -/
def BaseDiscFaceSmoothingIndexTwo
    (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    {z : mixedStageChord G (P.data ∅) ∅} {side : Bool}
    (a : OrdinaryFaceFibre G φ P ∅ z side) (node : ℝ) : Prop :=
  ∃ ε₁ > (0 : ℝ), ∃ r > (0 : ℝ), ∀ (ε : ℝ) (hε : 0 < ε), ε < ε₁ →
    ∀ g : Strip (P.data ∅) z z, IsOrdinaryDiscFaceSmoothing G φ a node hε r g →
      (fderiv ℝ (Q z z g).chart.sectionMap (Q z z g).center).index = 2

/-- **Every stage, sequence form.** At a face (either side) of every stage of the member, the empty
stage included, native strips approaching the preglues at scales `ε n → 0⁺` eventually have
`retainedIndex = 2` on the retained charts `Q` with their registered relative evidence. -/
theorem ordinarySmoothing_eventually_retainedIndex_eq_two (hw : StageWeight G φ P δ)
    (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q)
    {s : Finset E} (z : mixedStageChord G (P.data s) s) {side : Bool}
    (a : OrdinaryFaceFibre G φ P s z side) (node : ℝ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (g : ℕ → Strip (P.data s) z z)
    (hclose : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, IsOrdinaryDiscFaceSmoothing G φ a node (hε n) η (g n)) :
    ∀ᶠ n in atTop, retainedIndex G φ F aL P hw Q (g n) = 2 := by
  cases side
  · filter_upwards [eventually_ordinaryLowerSmoothing_class G φ P s z a node ε hε hε₀ g hclose]
      with n hn
    exact retainedIndex_eq_two_of_lowerClass G φ hw Q hQ z a (g n) hn
  · filter_upwards [eventually_ordinaryUpperSmoothing_class G φ P s z a node ε hε hε₀ g hclose]
      with n hn
    exact retainedIndex_eq_two_of_upperClass G φ hw Q hQ z a (g n) hn

/-- **Every stage, neighbourhood form: every genuine smoothing has retained index two.** At every
face (either side, every chord, every fibre element) of every stage, the empty stage included. -/
theorem ordinaryDiscFaceSmoothingRetainedIndexTwo (hw : StageWeight G φ P δ)
    (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q)
    {s : Finset E} {z : mixedStageChord G (P.data s) s} {side : Bool}
    (a : OrdinaryFaceFibre G φ P s z side) (node : ℝ) :
    OrdinaryDiscFaceSmoothingRetainedIndexTwo G φ hw Q a node := by
  cases side
  · obtain ⟨ε₁, hε₁, r, hr, H⟩ := exists_ordinaryLowerSmoothing_class_nhd G φ P s z a node
    exact ⟨ε₁, hε₁, r, hr, fun ε hε hεlt g hg ↦
      retainedIndex_eq_two_of_lowerClass G φ hw Q hQ z a g (H ε hε hεlt g hg)⟩
  · obtain ⟨ε₁, hε₁, r, hr, H⟩ := exists_ordinaryUpperSmoothing_class_nhd G φ P s z a node
    exact ⟨ε₁, hε₁, r, hr, fun ε hε hεlt g hg ↦
      retainedIndex_eq_two_of_upperClass G φ hw Q hQ z a g (H ε hε hεlt g hg)⟩

/-- **(I2), sequence form.** At a face (either side) of the base stage `∅`, native strips
approaching the preglues at scales `ε n → 0⁺` eventually have index two of the full derivative of
their retained base product chart. -/
theorem baseSmoothing_eventually_index_eq_two
    (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q)
    (z : mixedStageChord G (P.data ∅) ∅) {side : Bool}
    (a : OrdinaryFaceFibre G φ P ∅ z side) (node : ℝ)
    (ε : ℕ → ℝ) (hε : ∀ n, 0 < ε n) (hε₀ : Tendsto ε atTop (𝓝 0))
    (g : ℕ → Strip (P.data ∅) z z)
    (hclose : ∀ η > (0 : ℝ), ∀ᶠ n in atTop, IsOrdinaryDiscFaceSmoothing G φ a node (hε n) η (g n)) :
    ∀ᶠ n in atTop,
      (fderiv ℝ (Q z z (g n)).chart.sectionMap (Q z z (g n)).center).index = 2 := by
  cases side
  · filter_upwards [eventually_ordinaryLowerSmoothing_class G φ P ∅ z a node ε hε hε₀ g hclose]
      with n hn
    exact baseStage_index_eq_two_of_lowerClass G φ Q hQ z a (g n) hn
  · filter_upwards [eventually_ordinaryUpperSmoothing_class G φ P ∅ z a node ε hε hε₀ g hclose]
      with n hn
    exact baseStage_index_eq_two_of_upperClass G φ Q hQ z a (g n) hn

/-- **(I2), neighbourhood form: every genuine smoothing at the base stage has index two.** -/
theorem baseDiscFaceSmoothingIndexTwo
    (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
      RetainedBaseProductChoice G φ F aL P δ i o u)
    (hQ : RetainedBaseRelativeEvidence G φ F aL P Q)
    {z : mixedStageChord G (P.data ∅) ∅} {side : Bool}
    (a : OrdinaryFaceFibre G φ P ∅ z side) (node : ℝ) :
    BaseDiscFaceSmoothingIndexTwo G φ Q a node := by
  cases side
  · obtain ⟨ε₁, hε₁, r, hr, H⟩ := exists_ordinaryLowerSmoothing_class_nhd G φ P ∅ z a node
    exact ⟨ε₁, hε₁, r, hr, fun ε hε hεlt g hg ↦
      baseStage_index_eq_two_of_lowerClass G φ Q hQ z a g (H ε hε hεlt g hg)⟩
  · obtain ⟨ε₁, hε₁, r, hr, H⟩ := exists_ordinaryUpperSmoothing_class_nhd G φ P ∅ z a node
    exact ⟨ε₁, hε₁, r, hr, fun ε hε hεlt g hg ↦
      baseStage_index_eq_two_of_upperClass G φ Q hQ z a g (H ε hε hεlt g hg)⟩

end EveryStage

end JainFirst.Unconditional.DiscFaceIndex
