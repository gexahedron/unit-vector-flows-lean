module

public import JainFirst.Unconditional.SelectedSection.Main
public import JainFirst.Unconditional.SelectedSection.ConsumerFit

/-!
# Axiom audit of action `mixed-regularity--selected-physical-section`

Every public theorem of `Planes.lean`, `Main.lean` and `ConsumerFit.lean`, and the retained
definition `selectedSection`, depend only on the three standard axioms (enforced by `#guard_msgs`).
The `example`s confirm that the retained object exists for every member, every retained weight,
every stage `s ≠ ∅`, every chord pair and every strip with no further hypothesis, and that its
fields, the brane planes (part C) and the consumer shapes (part D) hold for it.
-/

/--
info: 'JainFirst.Unconditional.SelectedSection.spatialStripTube_boundaryPlanes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedSection.spatialStripTube_boundaryPlanes

/--
info: 'JainFirst.Unconditional.SelectedSection.CompletedPhysicalSection.boundaryPlanes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedSection.CompletedPhysicalSection.boundaryPlanes

/--
info: 'JainFirst.Unconditional.SelectedSection.CompletedPhysicalSection.centre_boundaryPlanes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedSection.CompletedPhysicalSection.centre_boundaryPlanes

/--
info: 'JainFirst.Unconditional.SelectedSection.CompletedPhysicalSection.planes_mem_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedSection.CompletedPhysicalSection.planes_mem_iff

/--
info: 'JainFirst.Unconditional.SelectedSection.exists_completedPhysicalSection_of_fredholmAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedSection.exists_completedPhysicalSection_of_fredholmAt

/--
info: 'JainFirst.Unconditional.SelectedSection.exists_selectedSection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedSection.exists_selectedSection

/--
info: 'JainFirst.Unconditional.SelectedSection.selectedSection' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedSection.selectedSection

/--
info: 'JainFirst.Unconditional.SelectedSection.selectedSection_proof_irrel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedSection.selectedSection_proof_irrel

/--
info: 'JainFirst.Unconditional.SelectedSection.selectedSection_background' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedSection.selectedSection_background

/--
info: 'JainFirst.Unconditional.SelectedSection.selectedSection_compactTube' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedSection.selectedSection_compactTube

/--
info: 'JainFirst.Unconditional.SelectedSection.selectedSection_map_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedSection.selectedSection_map_zero

/--
info: 'JainFirst.Unconditional.SelectedSection.selectedSection_ends_fixed' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedSection.selectedSection_ends_fixed

/--
info: 'JainFirst.Unconditional.SelectedSection.selectedSection_realized' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedSection.selectedSection_realized

/--
info: 'JainFirst.Unconditional.SelectedSection.selectedSection_hasFDerivAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedSection.selectedSection_hasFDerivAt

/--
info: 'JainFirst.Unconditional.SelectedSection.selectedSection_boundaryPlanes' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedSection.selectedSection_boundaryPlanes

/--
info: 'JainFirst.Unconditional.SelectedSection.CompletedPhysicalSection.spatialSectionOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedSection.CompletedPhysicalSection.spatialSectionOn

/--
info: 'JainFirst.Unconditional.SelectedSection.CompletedPhysicalSection.fredholmAt' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedSection.CompletedPhysicalSection.fredholmAt

/--
info: 'JainFirst.Unconditional.SelectedSection.CompletedPhysicalSection.chart_centre' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedSection.CompletedPhysicalSection.chart_centre

/--
info: 'JainFirst.Unconditional.SelectedSection.CompletedPhysicalSection.translationOrbit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedSection.CompletedPhysicalSection.translationOrbit

/--
info: 'JainFirst.Unconditional.SelectedSection.selectedSection_fredholm' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedSection.selectedSection_fredholm

/--
info: 'JainFirst.Unconditional.SelectedSection.selectedSection_spatialSectionOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedSection.selectedSection_spatialSectionOn

/--
info: 'JainFirst.Unconditional.SelectedSection.selectedSection_translationOrbit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedSection.selectedSection_translationOrbit

namespace JainFirst.Unconditional.SelectedSection.AuditCheck

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection
open scoped ENNReal Matrix.Norms.Operator

set_option synthInstance.maxSize 512

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

/-- B: the retained object, for every member, retained weight, stage `s ≠ ∅` and strip. -/
noncomputable example {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o) :
    CompletedPhysicalSection G φ a u δ :=
  selectedSection G φ P hw hs u

/-- A/B: the realization field of the retained object, with the original datum and branes. -/
example {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o) :
    (selectedSection G φ P hw hs u).chart.SectionRealized (P.data s) i o
      (graphBranes G φ JainFirst.Floer.V2.Label.vertex) (nativeStageBrane s) ∧
    (selectedSection G φ P hw hs u).tube.map 0 = u.map ∧
    HasFDerivAt (selectedSection G φ P hw hs u).chart.sectionMap
      (selectedSection G φ P hw hs u).linearization 0 :=
  ⟨selectedSection_realized G φ P hw hs u, selectedSection_map_zero G φ P hw hs u,
    selectedSection_hasFDerivAt G φ P hw hs u⟩

/-- C: the planes of the retained chart are the tangent planes of the original branes. -/
example {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o) :
    (selectedSection G φ P hw hs u).BoundaryPlanes :=
  selectedSection_boundaryPlanes G φ P hw hs u

/-- D: the proved node's predicate and the Fredholm property for the retained object. -/
example {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o) :
    MixedStageCompatibleCoreSpatialSectionOn G φ a u (selectedSection G φ P hw hs u).frame δ
      (selectedSection G φ P hw hs u).background ∧
    (selectedSection G φ P hw hs u).FredholmRound :=
  ⟨selectedSection_spatialSectionOn G φ P hw hs u, selectedSection_fredholm G φ P hw hs u⟩

end JainFirst.Unconditional.SelectedSection.AuditCheck
