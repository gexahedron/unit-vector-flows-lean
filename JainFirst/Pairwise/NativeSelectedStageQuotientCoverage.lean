module

public import JainFirst.Pairwise.NativeSelectedStageObservedOverlap
public import JainFirst.Unconditional.StageRegularity.Interfaces
public import JainFirst.Unconditional.SelectedTranslation.Main
import all JainFirst.Floer.StripCore
import all JainFirst.Floer.StripTopologyCore

/-! Pointwise coverage of the original quotient, not just of the set of
parametrized strips. The proper-stage chart uses the actual selected section.
The all-stage assembly takes only the separate empty-stage chart input. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedStageSmooth

open Floer Floer.V4 NativeInterface.V2 Analysis TrineAmbient
open Unconditional.OrdinaryStage Unconditional.SelectedWeight
open Unconditional.SelectedSection Unconditional.StageRegularity
open Unconditional.SelectedTranslation
open NativeSelectedStageQuotient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000

local instance quotientCoverageExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

variable {a : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
  {aL : HilbertParameters} (P : OrdinaryStageFamily G φ a F aL) {δ : ℝ}

/-- The centre of an observed actual phase-sliced chart of the original
weight. The section and both chords are for exactly the original P. -/
def HasObservedChartAt (s : Finset E) (i o : mixedStageChord G (P.data s) s)
    (q : Floer.StripModuli i o) : Prop :=
  ∃ (axes : Dart E → Vec3) (u : Strip (P.data s) i o) (hn : u.Nonstationary),
    stripPoint (P.data s) i o ⟨u,hn⟩ = q ∧
    ∃ (C : CompletedPhysicalSection G φ axes u δ)
      (orbit : StripW1p δ C.planes 4) (Q : ActualPhase C orbit),
      Nonempty (ObservedNativeQuotientAt (X := Q.slice.ker) G φ C q
        (C.linearization.comp Q.slice.ker.subtypeL))

/-- Every point of every proper-stage quotient has a chart for exactly
the original selected section and normalized shift orbit. -/
theorem exists_properStage_observedChartAt_point (hw : StageWeight G φ P δ)
    (hReg : RetainedRegular G φ P hw) {s : Finset E} (hs : s ≠ ∅)
    (i o : mixedStageChord G (P.data s) s) (q : Floer.StripModuli i o) :
    ∃ (u : Strip (P.data s) i o) (hn : u.Nonstationary),
      stripPoint (P.data s) i o ⟨u,hn⟩ = q ∧
      let C := selectedSection G φ P hw hs u
      ∃ Q : ActualPhase C (selectedOrbit G φ P hw hs u),
        Nonempty (ObservedNativeQuotientAt (X := Q.slice.ker) G φ C q
          (C.linearization.comp Q.slice.ker.subtypeL)) := by
  induction q using Quotient.inductionOn with
  | _ v =>
    exact ⟨v.val,v.property,rfl,exists_observedNativeQuotient G φ P hw hs v.val v.property
      (hReg s hs i o v.val v.property)⟩

/-- Under the one remaining empty-stage coverage premise, the native
charts cover every quotient of the same regular member at the same
positive weight. Any two charts returned for a fixed pair of chords have
the smooth transition supplied by `contDiffOn_observedNativeQuotient_transition`. -/
theorem allStages_observedChartAt_of_baseCoverage (hw : StageWeight G φ P δ)
    (hReg : RetainedRegular G φ P hw)
    (hBase : ∀ (i o : mixedStageChord G (P.data ∅) ∅) (q : Floer.StripModuli i o),
      HasObservedChartAt (δ := δ) G φ P ∅ i o q) :
    ∀ (s : Finset E) (i o : mixedStageChord G (P.data s) s) (q : Floer.StripModuli i o),
      HasObservedChartAt (δ := δ) G φ P s i o q := by
  intro s
  by_cases hs : s = ∅
  · subst s
    exact hBase
  · intro i o q
    obtain ⟨u,hn,hq,Q,hQ⟩ := exists_properStage_observedChartAt_point G φ P hw hReg hs i o q
    exact ⟨a,u,hn,hq,selectedSection G φ P hw hs u,selectedOrbit G φ P hw hs u,Q,hQ⟩

end JainFirst.Pairwise.NativeSelectedStageSmooth

/-- info: 'JainFirst.Pairwise.NativeSelectedStageSmooth.exists_properStage_observedChartAt_point' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSelectedStageSmooth.exists_properStage_observedChartAt_point

/-- info: 'JainFirst.Pairwise.NativeSelectedStageSmooth.allStages_observedChartAt_of_baseCoverage' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSelectedStageSmooth.allStages_observedChartAt_of_baseCoverage
