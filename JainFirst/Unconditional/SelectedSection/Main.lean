module

public import JainFirst.Unconditional.SelectedSection.Planes
public import JainFirst.Unconditional.SelectedWeight.ConsumerFit

/-!
# The retained selected-stage physical section

* `exists_completedPhysicalSection_of_fredholmAt`: the witnesses of
  `MixedStageCompatibleCoreFredholmAt G φ a u δ` (MixedStageCompatibleCoreFredholm.lean:77) form a
  `CompletedPhysicalSection` whose derivative has the Fredholm property `FredholmRound`. The end
  chords are fixed by every state because the tube reads the compact tube at fibre `0` on the two
  ends (`SpatialStripTube.map_at_start/finish`, `map_zero`).
* `exists_selectedSection`: for every member `P` of `OrdinaryStageFamily G φ a F aL`, every weight
  `δ` with `StageWeight G φ P δ` (action `mixed-regularity--selected-weight`), every stage `s ≠ ∅`,
  every chord pair and **every** strip `u`, such a section exists. Height stages:
  `stageWeight_fredholmAt` (SelectedWeight/ConsumerFit.lean:57). The full stage with disjoint final
  supports has no chords (third component of `StageWeight`, the content of `finalStageChordless`,
  SelectedWeight/Main.lean:97; cited, not reproved).
* `selectedSection`: the retained object `Cᵤ`, defined by `Classical.choose` (the only choice) of
  `exists_selectedSection`. Its value depends only on `(a, u, δ)`; the proofs `hw`, `hs` are
  irrelevant (`selectedSection_proof_irrel`).
* `selectedSection_*`: the fields of the retained object.

No hypothesis is placed on the strip. The jet background and its compactness are produced inside
the compatible-core Fredholm theorem from the round chord ends (field `ends_round` of the class);
no all-order end jet is used.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator Topology

namespace JainFirst.Unconditional.SelectedSection

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Analysis JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Iₛ" => sphereProductModel D
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "σ" => sphereProductForm D
local notation "Point" => (ℝ × ℝ)
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex
local notation "core" u:max => MixedStageCompatibleCoreMap.ofStrip G u

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The witnesses of the compatible-core Fredholm statement at an actual strip are a completed
physical section with Fredholm derivative of the round index. -/
theorem exists_completedPhysicalSection_of_fredholmAt (axes : D → Vec3) {A : StripData σ}
    {stage : Finset E} {i o : mixedStageChord G A stage} (u : Strip A i o) {δ : ℝ}
    (h : MixedStageCompatibleCoreFredholmAt G φ axes u δ) :
    ∃ C : CompletedPhysicalSection G φ axes u δ, C.FredholmRound := by
  obtain ⟨T, b, hb, S, U, hU, hG, hF, hBg, hTube, hMap, hReal, hFD, hL, hIdx, hR⟩ := h
  refine ⟨⟨T, b, hb, S, U, hU, hG, hF, hBg, hTube, hMap, fun c t ↦ ⟨?_, ?_⟩, hReal, hFD⟩,
    And.intro hL (And.intro hIdx hR)⟩
  · exact (S.map_at_start c t).trans
      ((S.map_zero _).symm.trans (congrArg (fun g ↦ g (chordStart, t)) hMap))
  · exact (S.map_at_finish c t).trans
      ((S.map_zero _).symm.trans (congrArg (fun g ↦ g (chordFinish, t)) hMap))

/-- Every strip of every stage `s ≠ ∅` of every member has a completed physical section at a
retained weight, with Fredholm derivative of the round index. No hypothesis on the strip. -/
theorem exists_selectedSection {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) :
    ∃ C : CompletedPhysicalSection G φ a u δ, C.FredholmRound := by
  by_cases h : HeightStage G s
  · exact exists_completedPhysicalSection_of_fredholmAt G φ a u (stageWeight_fredholmAt G φ P hw h u)
  · have hfull : s = Finset.univ ∧ FinalDisjoint G := by
      by_contra h'
      exact h ⟨hs, h'⟩
    obtain ⟨rfl, hd⟩ := hfull
    exact (@IsEmpty.false _ (hw.2.2 hd) i).elim

/-- **The retained completed physical section** `Cᵤ` of the strip `u` of the stage `s ≠ ∅` of the
member `P`, at the retained weight `δ`: its frame `Fᵤ` is `.frame`, its tube `Tᵤ` is `.tube`, its
moving trace planes are `.planes`, its chart `.chart`, its derivative at the centre
`.linearization`. -/
def selectedSection {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s}
    (u : Strip (P.data s) i o) : CompletedPhysicalSection G φ a u δ :=
  Classical.choose (exists_selectedSection G φ P hw hs u)

section Fields

/-- The retained object depends only on `P, δ, s, i, o, u`, not on the proofs. -/
theorem selectedSection_proof_irrel {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o)
    (hw' : StageWeight G φ P δ) (hs' : s ≠ ∅) :
    selectedSection G φ P hw hs u = selectedSection G φ P hw' hs' u :=
  rfl

/-- Retained frame and true jet background. -/
theorem selectedSection_background {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o) :
    ∀ z ∈ Floer.closedStrip, (selectedSection G φ P hw hs u).background z =
      mixedStageCompatibleCoreSpatialJetAt G a (core u) (selectedSection G φ P hw hs u).frame z :=
  (selectedSection G φ P hw hs u).background_eq

/-- The retained tube has the canonical compact tube of the core and the retained frame. -/
theorem selectedSection_compactTube {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o) :
    (selectedSection G φ P hw hs u).tube.compactTube =
      mixedStageCompatibleCoreSpatialCompactTube G φ a (core u)
        (selectedSection G φ P hw hs u).frame :=
  (selectedSection G φ P hw hs u).compactTube_eq

/-- The centre of the retained section is the original strip. -/
theorem selectedSection_map_zero {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o) :
    (selectedSection G φ P hw hs u).tube.map 0 = u.map :=
  (selectedSection G φ P hw hs u).map_zero

/-- Every state of the retained chart keeps the two original end chords. -/
theorem selectedSection_ends_fixed {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o)
    (b : StripW1p δ (selectedSection G φ P hw hs u).planes 4)
    (t : ChordInterval) :
    (selectedSection G φ P hw hs u).tube.map b (chordStart, t) = u.map (chordStart, t) ∧
      (selectedSection G φ P hw hs u).tube.map b (chordFinish, t) = u.map (chordFinish, t) :=
  (selectedSection G φ P hw hs u).ends_fixed b t

/-- The retained chart realizes the original nonlinear residual of `P.data s` on the full
weighted domain, with the original chords and the original vertex and stage branes. -/
theorem selectedSection_realized {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o) :
    (selectedSection G φ P hw hs u).chart.SectionRealized (P.data s) i o B₀ (nativeStageBrane s) :=
  (selectedSection G φ P hw hs u).realized

/-- The retained section has the retained linearization as its derivative at the centre. -/
theorem selectedSection_hasFDerivAt {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o) :
    HasFDerivAt (selectedSection G φ P hw hs u).chart.sectionMap
      (selectedSection G φ P hw hs u).linearization 0 :=
  (selectedSection G φ P hw hs u).hasFDerivAt

/-- The retained planes are the tangent planes of the original branes along the boundary of
every state of the retained tube region (part C). -/
theorem selectedSection_boundaryPlanes {a : D → Vec3} {εL : ℝ}
    {F : TrineAmbient.TrineKleinHilbertHeightFamily εL} {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {s : Finset E} (hs : s ≠ ∅) {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o) :
    (selectedSection G φ P hw hs u).BoundaryPlanes :=
  (selectedSection G φ P hw hs u).boundaryPlanes

end Fields

end JainFirst.Unconditional.SelectedSection
