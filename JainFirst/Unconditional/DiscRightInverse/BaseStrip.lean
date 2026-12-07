module

public import JainFirst.Unconditional.DiscRightInverse.NodeEvaluationGeneral
public import JainFirst.Unconditional.DiscFaceIndex.SmoothingBaseIndex

/-!
# The strip side of the nodal inverse at the base stage `∅` (lane `disc_right_inverse`, (S5))

At the base stage there is no selected section. The retained objects are a choice `Q` of retained
base product charts (`RetainedBaseProductChoice`,
Pairwise/NativeBaseStageRetainedProductChoice.lean:38)
carrying `hQ : RetainedBaseRelativeEvidence G φ F aL P Q`
(Pairwise/NativeBaseStageRelativeRetainedRegistration.lean:43). For a chord `z` of `P.data ∅`
write `Qz := Q z z (chordStationaryStrip (P.data ∅) z)`, with chart `Qz.chart`, centre
`Qz.center` (not `0`), realized with the branes `graphBranes G φ .vertex` / `nativeStageBrane ∅`.

* `baseStationaryChart`: `Qz.chart` and `Qz.center` as a `StationaryRegularChart` — the
  realization, the centre in the core over the stationary strip, the vanishing section and the
  surjective derivative from `RetainedBaseProductChoice.spec`, Fredholm from `hQ.fredholm`, index
  zero from `baseStage_stationary_index_eq_zero` (DiscFaceIndex/SmoothingBaseIndex.lean:70).
* `baseStationary_isInvertible`: `fderiv ℝ Qz.chart.sectionMap Qz.center` is invertible (onto,
  Fredholm, index zero ⇒ injective); `baseStripInverse` its inverse, two-sided
  (`baseStripInverse_spec`).
* `lowerBaseNodeEvaluation`, `upperBaseNodeEvaluation`: the node evaluations of `Qz.chart` at
  `Qz.center` at `(s₀, 0)` / `(s₀, 1)`, into the model spaces of the vertex brane and of
  `nativeStageBrane ∅`, with `_spec`, `_smooth`, `_unique`, `_variation`.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.DiscRightInverse

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface
  JainFirst.NativeInterface.V2 JainFirst.Unconditional.OrdinaryStage
  JainFirst.Unconditional.DiscFaceIndex JainFirst.Pairwise.NativeBaseStage
  JainFirst.Pairwise.NativeBaseStageRelativeRetainedPacket

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

local instance baseStripExponentInst : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)
  {axes : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
  {aL : JainFirst.Analysis.HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL} {δ : ℝ}
  (Q : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o),
    RetainedBaseProductChoice G φ F aL P δ i o u)
  (hQ : RetainedBaseRelativeEvidence G φ F aL P Q) (z : mixedStageChord G (P.data ∅) ∅)

local notation "Iₛ" => sphereProductModel (Dart E)
local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))
local notation "B₀" => graphBranes G φ Floer.V2.Label.vertex
local notation "Qz" => Q z z (chordStationaryStrip (P.data ∅) z)

/-- **(S5) The retained base chart of the stationary strip at `z`** as a regular chart: the chart
`Qz.chart` and the centre `Qz.center` themselves. -/
def baseStationaryChart :
    StationaryRegularChart (P.data ∅) z z (B₀) (nativeStageBrane ∅) δ
      (chordStationaryStrip (P.data ∅) z) where
  chart := (Qz).chart
  centre := (Qz).center
  realized := (Qz).spec.1
  centre_mem := (Qz).spec.2.1
  map_centre := (Qz).spec.2.2.1
  section_centre := (Qz).spec.2.2.2.1
  hasFDerivAt := (Qz).spec.2.2.2.2.1
  fredholm := hQ.fredholm z z _
  onto := (Qz).spec.2.2.2.2.2
  index_eq_zero := baseStage_stationary_index_eq_zero G φ Q hQ z

theorem baseStationaryChart_chart : (baseStationaryChart G φ Q hQ z).chart = (Qz).chart := rfl

theorem baseStationaryChart_centre : (baseStationaryChart G φ Q hQ z).centre = (Qz).center := rfl

include hQ in
/-- **(S5) The full derivative of the retained base chart at its centre, at the stationary strip,
is invertible** (onto by `RetainedBaseProductChoice.spec`, Fredholm by
`RetainedBaseRelativeEvidence.fredholm`, index zero by `baseStage_stationary_index_eq_zero`). -/
theorem baseStationary_isInvertible :
    (fderiv ℝ (Qz).chart.sectionMap (Qz).center).IsInvertible :=
  (baseStationaryChart G φ Q hQ z).isInvertible

/-- **(S5) The strip inverse at `∅`**: the inverse of the full derivative of `Qz.chart` at
`Qz.center`. -/
def baseStripInverse : StripLp (E := Fibre) 4 →L[ℝ] StripW1p δ (Qz).chart.planes 4 :=
  (fderiv ℝ (Qz).chart.sectionMap (Qz).center).inverse

include hQ in
/-- **(S5)** The strip inverse at `∅` is a two-sided inverse. -/
theorem baseStripInverse_spec :
    (fderiv ℝ (Qz).chart.sectionMap (Qz).center).comp (baseStripInverse G φ Q z) =
        ContinuousLinearMap.id ℝ _ ∧
      (baseStripInverse G φ Q z).comp (fderiv ℝ (Qz).chart.sectionMap (Qz).center) =
        ContinuousLinearMap.id ℝ _ :=
  (baseStationaryChart G φ Q hQ z).inverse_spec

/-- The lower node of the centre lies over the start of the chord, for every `s₀`. -/
theorem baseStationary_endpoint_lower (s₀ : ℝ) :
    stripMap ((Qz).chart.map (Qz).center) (s₀, 0) = z.val chordStart := by
  rw [(Qz).spec.2.2.1]
  exact stripMap_chordStationaryStrip_lower z s₀

/-- The upper node of the centre lies over the end of the chord, for every `s₀`. -/
theorem baseStationary_endpoint_upper (s₀ : ℝ) :
    stripMap ((Qz).chart.map (Qz).center) (s₀, 1) = z.val chordFinish := by
  rw [(Qz).spec.2.2.1]
  exact stripMap_chordStationaryStrip_upper z s₀

/-- **(S5) The lower node evaluation at `∅`**, of `Qz.chart` at `Qz.center`, at `(s₀, 0)`, into the
model space of the vertex brane read in its chart at `y`. -/
abbrev lowerBaseNodeEvaluation (s₀ : ℝ) (y : (B₀).carrier) :
    StripW1p δ (Qz).chart.planes 4 →L[ℝ] (B₀).modelSpace :=
  lowerChartNodeEvaluation (Qz).chart (Qz).center (B₀) s₀ y

/-- **(S5) The upper node evaluation at `∅`**, into the model space of `nativeStageBrane ∅`. -/
abbrev upperBaseNodeEvaluation (s₀ : ℝ) (y : (nativeStageBrane (∅ : Finset E)).carrier) :
    StripW1p δ (Qz).chart.planes 4 →L[ℝ] (nativeStageBrane (∅ : Finset E)).modelSpace :=
  upperChartNodeEvaluation (Qz).chart (Qz).center (nativeStageBrane ∅) s₀ y

/-- **(S5) Defining property, lower side, every element.** -/
theorem lowerBaseNodeEvaluation_spec (s₀ : ℝ) {y : (B₀).carrier}
    (hy : (B₀).embedding y = z.val chordStart) (x : StripW1p δ (Qz).chart.planes 4) :
    tangentSpaceCast Iₛ ((B₀).embedding y) (stripMap ((Qz).chart.map (Qz).center) (s₀, 0))
        (mfderiv (B₀).model Iₛ (B₀).embedding y (lowerBaseNodeEvaluation G φ Q z s₀ y x)) =
      ((Qz).chart.frame (Qz).center (s₀, 0)).symm
        (stripPointValue δ (Qz).chart.planes (s₀, 0) (lowerPoint_mem s₀) x) :=
  lowerChartNodeEvaluation_spec (Qz).spec.1 (Qz).spec.2.1 (vertexBrane_valid G φ) s₀
    (hy.trans (baseStationary_endpoint_lower G φ Q z s₀).symm) x

/-- **(S5) Defining property, upper side, every element.** -/
theorem upperBaseNodeEvaluation_spec (s₀ : ℝ) {y : (nativeStageBrane (∅ : Finset E)).carrier}
    (hy : (nativeStageBrane (∅ : Finset E)).embedding y = z.val chordFinish)
    (x : StripW1p δ (Qz).chart.planes 4) :
    tangentSpaceCast Iₛ ((nativeStageBrane (∅ : Finset E)).embedding y)
        (stripMap ((Qz).chart.map (Qz).center) (s₀, 1))
        (mfderiv (nativeStageBrane (∅ : Finset E)).model Iₛ
          (nativeStageBrane (∅ : Finset E)).embedding y (upperBaseNodeEvaluation G φ Q z s₀ y x)) =
      ((Qz).chart.frame (Qz).center (s₀, 1)).symm
        (stripPointValue δ (Qz).chart.planes (s₀, 1) (upperPoint_mem s₀) x) :=
  upperChartNodeEvaluation_spec (Qz).spec.1 (Qz).spec.2.1 (nativeStageBrane_valid ∅) s₀
    (hy.trans (baseStationary_endpoint_upper G φ Q z s₀).symm) x

/-- **(S5) Smooth variations, lower side.** -/
theorem lowerBaseNodeEvaluation_smooth (s₀ : ℝ) {y : (B₀).carrier}
    (hy : (B₀).embedding y = z.val chordStart) (ξ : ℝ × ℝ → Fibre)
    (x : StripW1p δ (Qz).chart.planes 4) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (x.val : ℝ × ℝ → Fibre × Fibre × Fibre) =ᵐ[volume.restrict Floer.openStrip]
      stripJet δ ξ) :
    tangentSpaceCast Iₛ ((B₀).embedding y) (stripMap ((Qz).chart.map (Qz).center) (s₀, 0))
        (mfderiv (B₀).model Iₛ (B₀).embedding y (lowerBaseNodeEvaluation G φ Q z s₀ y x)) =
      ((Qz).chart.frame (Qz).center (s₀, 0)).symm (ξ (s₀, 0)) :=
  lowerChartNodeEvaluation_smooth (Qz).spec.1 (Qz).spec.2.1 (vertexBrane_valid G φ) s₀
    (hy.trans (baseStationary_endpoint_lower G φ Q z s₀).symm) ξ x hξ hjet

/-- **(S5) Smooth variations, upper side.** -/
theorem upperBaseNodeEvaluation_smooth (s₀ : ℝ) {y : (nativeStageBrane (∅ : Finset E)).carrier}
    (hy : (nativeStageBrane (∅ : Finset E)).embedding y = z.val chordFinish) (ξ : ℝ × ℝ → Fibre)
    (x : StripW1p δ (Qz).chart.planes 4) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (x.val : ℝ × ℝ → Fibre × Fibre × Fibre) =ᵐ[volume.restrict Floer.openStrip]
      stripJet δ ξ) :
    tangentSpaceCast Iₛ ((nativeStageBrane (∅ : Finset E)).embedding y)
        (stripMap ((Qz).chart.map (Qz).center) (s₀, 1))
        (mfderiv (nativeStageBrane (∅ : Finset E)).model Iₛ
          (nativeStageBrane (∅ : Finset E)).embedding y (upperBaseNodeEvaluation G φ Q z s₀ y x)) =
      ((Qz).chart.frame (Qz).center (s₀, 1)).symm (ξ (s₀, 1)) :=
  upperChartNodeEvaluation_smooth (Qz).spec.1 (Qz).spec.2.1 (nativeStageBrane_valid ∅) s₀
    (hy.trans (baseStationary_endpoint_upper G φ Q z s₀).symm) ξ x hξ hjet

/-- **(S5) Uniqueness, lower side.** -/
theorem lowerBaseNodeEvaluation_unique (s₀ : ℝ) {y : (B₀).carrier}
    (hy : (B₀).embedding y = z.val chordStart)
    (L : StripW1p δ (Qz).chart.planes 4 →L[ℝ] (B₀).modelSpace)
    (hL : ∀ (ξ : ℝ × ℝ → Fibre) (x : StripW1p δ (Qz).chart.planes 4),
      ContDiffOn ℝ ∞ ξ Floer.closedStrip → HasCompactSupport ξ →
      (∀ s, ξ (s, 0) ∈ (Qz).chart.planes false s ∧ ξ (s, 1) ∈ (Qz).chart.planes true s) →
      (x.val : ℝ × ℝ → Fibre × Fibre × Fibre) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ →
      tangentSpaceCast Iₛ ((B₀).embedding y) (stripMap ((Qz).chart.map (Qz).center) (s₀, 0))
          (mfderiv (B₀).model Iₛ (B₀).embedding y (L x)) =
        ((Qz).chart.frame (Qz).center (s₀, 0)).symm (ξ (s₀, 0))) :
    L = lowerBaseNodeEvaluation G φ Q z s₀ y :=
  lowerChartNodeEvaluation_unique (Qz).spec.1 (Qz).spec.2.1 (vertexBrane_valid G φ) s₀
    (hy.trans (baseStationary_endpoint_lower G φ Q z s₀).symm) L hL

/-- **(S5) Uniqueness, upper side.** -/
theorem upperBaseNodeEvaluation_unique (s₀ : ℝ) {y : (nativeStageBrane (∅ : Finset E)).carrier}
    (hy : (nativeStageBrane (∅ : Finset E)).embedding y = z.val chordFinish)
    (L : StripW1p δ (Qz).chart.planes 4 →L[ℝ] (nativeStageBrane (∅ : Finset E)).modelSpace)
    (hL : ∀ (ξ : ℝ × ℝ → Fibre) (x : StripW1p δ (Qz).chart.planes 4),
      ContDiffOn ℝ ∞ ξ Floer.closedStrip → HasCompactSupport ξ →
      (∀ s, ξ (s, 0) ∈ (Qz).chart.planes false s ∧ ξ (s, 1) ∈ (Qz).chart.planes true s) →
      (x.val : ℝ × ℝ → Fibre × Fibre × Fibre) =ᵐ[volume.restrict Floer.openStrip] stripJet δ ξ →
      tangentSpaceCast Iₛ ((nativeStageBrane (∅ : Finset E)).embedding y)
          (stripMap ((Qz).chart.map (Qz).center) (s₀, 1))
          (mfderiv (nativeStageBrane (∅ : Finset E)).model Iₛ
            (nativeStageBrane (∅ : Finset E)).embedding y (L x)) =
        ((Qz).chart.frame (Qz).center (s₀, 1)).symm (ξ (s₀, 1))) :
    L = upperBaseNodeEvaluation G φ Q z s₀ y :=
  upperChartNodeEvaluation_unique (Qz).spec.1 (Qz).spec.2.1 (nativeStageBrane_valid ∅) s₀
    (hy.trans (baseStationary_endpoint_upper G φ Q z s₀).symm) L hL

/-- **(S5) The physical meaning, lower side**: the derivative of the actual node map of the states
`Qz.center + t • x`. -/
theorem lowerBaseNodeEvaluation_variation (s₀ : ℝ) {y : (B₀).carrier}
    (hy : (B₀).embedding y = z.val chordStart) (ξ : ℝ × ℝ → Fibre)
    (x : StripW1p δ (Qz).chart.planes 4) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (x.val : ℝ × ℝ → Fibre × Fibre × Fibre) =ᵐ[volume.restrict Floer.openStrip]
      stripJet δ ξ) :
    HasMFDerivAt 𝓘(ℝ) Iₛ (fun t : ℝ ↦ stripMap ((Qz).chart.map ((Qz).center + t • x)) (s₀, 0)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (tangentSpaceCast Iₛ ((B₀).embedding y) (stripMap ((Qz).chart.map (Qz).center) (s₀, 0))
          (mfderiv (B₀).model Iₛ (B₀).embedding y (lowerBaseNodeEvaluation G φ Q z s₀ y x)))) :=
  lowerChartNodeEvaluation_variation (Qz).spec.1 (Qz).spec.2.1 (vertexBrane_valid G φ) s₀
    (hy.trans (baseStationary_endpoint_lower G φ Q z s₀).symm) ξ x hξ hjet

/-- **(S5) The physical meaning, upper side.** -/
theorem upperBaseNodeEvaluation_variation (s₀ : ℝ)
    {y : (nativeStageBrane (∅ : Finset E)).carrier}
    (hy : (nativeStageBrane (∅ : Finset E)).embedding y = z.val chordFinish) (ξ : ℝ × ℝ → Fibre)
    (x : StripW1p δ (Qz).chart.planes 4) (hξ : ContDiffOn ℝ ∞ ξ Floer.closedStrip)
    (hjet : (x.val : ℝ × ℝ → Fibre × Fibre × Fibre) =ᵐ[volume.restrict Floer.openStrip]
      stripJet δ ξ) :
    HasMFDerivAt 𝓘(ℝ) Iₛ (fun t : ℝ ↦ stripMap ((Qz).chart.map ((Qz).center + t • x)) (s₀, 1)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight
        (tangentSpaceCast Iₛ ((nativeStageBrane (∅ : Finset E)).embedding y)
          (stripMap ((Qz).chart.map (Qz).center) (s₀, 1))
          (mfderiv (nativeStageBrane (∅ : Finset E)).model Iₛ
            (nativeStageBrane (∅ : Finset E)).embedding y
            (upperBaseNodeEvaluation G φ Q z s₀ y x)))) :=
  upperChartNodeEvaluation_variation (Qz).spec.1 (Qz).spec.2.1 (nativeStageBrane_valid ∅) s₀
    (hy.trans (baseStationary_endpoint_upper G φ Q z s₀).symm) ξ x hξ hjet

end JainFirst.Unconditional.DiscRightInverse
