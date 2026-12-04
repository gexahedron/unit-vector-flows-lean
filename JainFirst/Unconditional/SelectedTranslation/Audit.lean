module

public import JainFirst.Unconditional.SelectedTranslation.Main
public import JainFirst.Unconditional.SelectedTranslation.ConsumerFit

/-!
# Axiom audit of actions `mixed-regularity--represented-translation-jet` and
`mixed-regularity--translation-jet-nonzero`

Every definition and public theorem of `Interfaces.lean`, `Main.lean` and `ConsumerFit.lean`
depends only on the standard axioms (enforced by `#guard_msgs`). The `example`s confirm that each
interface statement is proved with no further hypothesis: for every member, every weight of it,
every stage `s ≠ ∅`, every chord pair and every strip (nonstationarity only for action 2).
-/

/--
info: 'JainFirst.Unconditional.SelectedTranslation.sectionTranslationJet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.sectionTranslationJet

/--
info: 'JainFirst.Unconditional.SelectedTranslation.SectionTranslationRepresented' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.SectionTranslationRepresented

/--
info: 'JainFirst.Unconditional.SelectedTranslation.RepresentedTranslationJetAction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.RepresentedTranslationJetAction

/--
info: 'JainFirst.Unconditional.SelectedTranslation.closedStrip_mem_nhds_of_openStrip' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.closedStrip_mem_nhds_of_openStrip

/--
info: 'JainFirst.Unconditional.SelectedTranslation.stripJet_ae_eq_of_eqOn' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.stripJet_ae_eq_of_eqOn

/--
info: 'JainFirst.Unconditional.SelectedTranslation.stripW1p_eq_of_ae_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.stripW1p_eq_of_ae_eq

/--
info: 'JainFirst.Unconditional.SelectedTranslation.fderiv_horizontal_eq_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.fderiv_horizontal_eq_zero

/--
info: 'JainFirst.Unconditional.SelectedTranslation.stripMap_eq_of_not_nonstationary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.stripMap_eq_of_not_nonstationary

/--
info: 'JainFirst.Unconditional.SelectedTranslation.translationField_eq_zero_of_not_nonstationary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.translationField_eq_zero_of_not_nonstationary

/--
info: 'JainFirst.Unconditional.SelectedTranslation.sectionTranslationJet_ae_eq_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.sectionTranslationJet_ae_eq_field

/--
info: 'JainFirst.Unconditional.SelectedTranslation.sectionTranslationRepresented_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.sectionTranslationRepresented_unique

/--
info: 'JainFirst.Unconditional.SelectedTranslation.sectionTranslationRepresented_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.sectionTranslationRepresented_zero

/--
info: 'JainFirst.Unconditional.SelectedTranslation.exists_selectedOrbit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.exists_selectedOrbit

/--
info: 'JainFirst.Unconditional.SelectedTranslation.selectedOrbit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.selectedOrbit

/--
info: 'JainFirst.Unconditional.SelectedTranslation.selectedOrbit_proof_irrel' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.selectedOrbit_proof_irrel

/--
info: 'JainFirst.Unconditional.SelectedTranslation.selectedOrbit_represented' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.selectedOrbit_represented

/--
info: 'JainFirst.Unconditional.SelectedTranslation.selectedOrbit_jet' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.selectedOrbit_jet

/--
info: 'JainFirst.Unconditional.SelectedTranslation.selectedOrbit_jet_field' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.selectedOrbit_jet_field

/--
info: 'JainFirst.Unconditional.SelectedTranslation.selectedOrbit_unique' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.selectedOrbit_unique

/--
info: 'JainFirst.Unconditional.SelectedTranslation.existsUnique_selectedOrbit' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.existsUnique_selectedOrbit

/--
info: 'JainFirst.Unconditional.SelectedTranslation.selectedOrbit_eq_zero_of_not_nonstationary' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.selectedOrbit_eq_zero_of_not_nonstationary

/--
info: 'JainFirst.Unconditional.SelectedTranslation.selectedOrbit_translation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.selectedOrbit_translation

/--
info: 'JainFirst.Unconditional.SelectedTranslation.selectedOrbit_ne_zero' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.selectedOrbit_ne_zero

/--
info: 'JainFirst.Unconditional.SelectedTranslation.selectedOrbit_slice' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.selectedOrbit_slice

/--
info: 'JainFirst.Unconditional.SelectedTranslation.selectedOrbit_linearization' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.selectedOrbit_linearization

/--
info: 'JainFirst.Unconditional.SelectedTranslation.selectedOrbit_ne_zero_iff' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.selectedOrbit_ne_zero_iff

/--
info: 'JainFirst.Unconditional.SelectedTranslation.TranslationJetNonzeroAction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.TranslationJetNonzeroAction

/--
info: 'JainFirst.Unconditional.SelectedTranslation.representedTranslationJetAction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.representedTranslationJetAction

/--
info: 'JainFirst.Unconditional.SelectedTranslation.translationJetNonzeroAction' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.translationJetNonzeroAction

/--
info: 'JainFirst.Unconditional.SelectedTranslation.MemberTranslation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.MemberTranslation

/--
info: 'JainFirst.Unconditional.SelectedTranslation.memberTranslation_of_stageWeight' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.memberTranslation_of_stageWeight

/--
info: 'JainFirst.Unconditional.SelectedTranslation.selectedOrbit_of_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.selectedOrbit_of_cap

/--
info: 'JainFirst.Unconditional.SelectedTranslation.memberTranslation_of_cap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.memberTranslation_of_cap

/--
info: 'JainFirst.Unconditional.SelectedTranslation.TranslationBelowCap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.TranslationBelowCap

/--
info: 'JainFirst.Unconditional.SelectedTranslation.TranslationOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.TranslationOrder

/--
info: 'JainFirst.Unconditional.SelectedTranslation.translationBelowCap' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.translationBelowCap

/--
info: 'JainFirst.Unconditional.SelectedTranslation.translationOrder' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.translationOrder

/--
info: 'JainFirst.Unconditional.SelectedTranslation.selectedTranslation' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.selectedTranslation

/--
info: 'JainFirst.Unconditional.SelectedTranslation.sectionTubeFrame_zero_eq' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.sectionTubeFrame_zero_eq

/--
info: 'JainFirst.Unconditional.SelectedTranslation.selectedOrbit_jet_centreTubeFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.selectedOrbit_jet_centreTubeFrame

/--
info: 'JainFirst.Unconditional.SelectedTranslation.selectedOrbit_rawJet_of_centreFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.selectedOrbit_rawJet_of_centreFrame

/--
info: 'JainFirst.Unconditional.SelectedTranslation.selectedOrbit_quotientInputs_of_centreFrame' depends on axioms: [propext, Classical.choice, Quot.sound]
-/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.SelectedTranslation.selectedOrbit_quotientInputs_of_centreFrame

namespace JainFirst.Unconditional.SelectedTranslation.AuditCheck

open MeasureTheory
open scoped ENNReal Manifold
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.SelectedTranslation

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E] (G : Graph V E)
  (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "Fibre" => (Dart E → EuclideanSpace ℝ (Fin 2))

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- Action 1: every member, every weight, every stage `s ≠ ∅`, every chord pair, every strip. -/
example : RepresentedTranslationJetAction G φ := representedTranslationJetAction G φ

/-- Action 2: every nonstationary strip. -/
example : TranslationJetNonzeroAction G φ := translationJetNonzeroAction G φ

/-- From the cap. -/
example : TranslationBelowCap G φ := translationBelowCap G φ

/-- The order of choices. -/
example : TranslationOrder G φ := translationOrder G φ

/-- The retained element exists for every strip with no hypothesis beyond `hw`, `hs`, and its jet is
the physical longitudinal vector of `u` in the retained centre tube frame, and in the field read from
the retained frame `Fᵤ`. -/
example {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o) :
    ((selectedOrbit G φ P hw hs u).val : ℝ × ℝ → Fibre × Fibre × Fibre)
      =ᵐ[(volume : Measure (ℝ × ℝ)).restrict Floer.openStrip]
      stripJet δ (fun z ↦ ((selectedSection G φ P hw hs u).tube.frame 0 z : Fibre ≃L[ℝ] Fibre)
        (mfderiv 𝓘(ℝ, ℝ × ℝ) (sphereProductModel (Dart E)) (stripMap u.map) z (1, 0))) ∧
    ((selectedOrbit G φ P hw hs u).val : ℝ × ℝ → Fibre × Fibre × Fibre)
      =ᵐ[(volume : Measure (ℝ × ℝ)).restrict Floer.openStrip]
      stripJet δ (mixedStageCompatibleCoreTranslationField G φ a u
        (selectedSection G φ P hw hs u).frame) ∧
    (selectedSection G φ P hw hs u).linearization (selectedOrbit G φ P hw hs u) = 0 :=
  ⟨selectedOrbit_jet G φ P hw hs u, selectedOrbit_jet_field G φ P hw hs u,
    selectedOrbit_linearization G φ P hw hs u⟩

/-- Uniqueness and the stationary case. -/
example {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o) :
    (∃! x, SectionTranslationRepresented (selectedSection G φ P hw hs u) x) ∧
      (¬ u.Nonstationary → selectedOrbit G φ P hw hs u = 0) ∧
      (selectedOrbit G φ P hw hs u ≠ 0 ↔ u.Nonstationary) :=
  ⟨existsUnique_selectedOrbit G φ P hw hs u,
    selectedOrbit_eq_zero_of_not_nonstationary G φ P hw hs u,
    selectedOrbit_ne_zero_iff G φ P hw hs u⟩

/-- Action 2 with the normalizing functional, from `u.Nonstationary` only. -/
example {a : Dart E → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}
    (hw : StageWeight G φ P δ) {s : Finset E} (hs : s ≠ ∅)
    {i o : mixedStageChord G (P.data s) s} (u : Strip (P.data s) i o) (hu : u.Nonstationary) :
    selectedOrbit G φ P hw hs u ≠ 0 ∧
      ∃ slice : StripW1p δ (selectedSection G φ P hw hs u).planes 4 →L[ℝ] ℝ,
        slice (selectedOrbit G φ P hw hs u) = 1 :=
  ⟨selectedOrbit_ne_zero G φ P hw hs u hu, selectedOrbit_slice G φ P hw hs u hu⟩

/-- Every cap and every weight below it, for every member. -/
example (a : Dart E → Vec3) (ε : ℝ) (hcap : HeightWeightCap G φ a ε) (δ : ℝ) (hδ : 0 < δ)
    (hδε : δ < ε) {εL : ℝ} (F : TrineAmbient.TrineKleinHilbertHeightFamily εL)
    (aL : JainFirst.Analysis.HilbertParameters) (P : OrdinaryStageFamily G φ a F aL) :
    MemberTranslation G φ P δ :=
  memberTranslation_of_cap G φ hcap hδ hδε P

end JainFirst.Unconditional.SelectedTranslation.AuditCheck
