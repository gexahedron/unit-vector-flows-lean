module

public import JainFirst.Pairwise.NativeBaseStagePacketIsolatedProductIndex
public import JainFirst.Pairwise.NativeSelectedStageIsolatedIndex

/-! The two actual operators in the all-stage isolated index statement:
the common realized product at the empty stage, and the retained selected
section at every proper stage. Both statements use the same member P,
the same original weight, and the original native quotient. -/

@[expose] public noncomputable section

open Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeStageIsolatedIndexAllStages

open Floer Floer.V4 TrineAmbient NativeInterface.V2 GraphCoefficients OrdinaryStageBase
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.PSS
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.StageRegularity NativeBaseStage NativeSelectedStageQuotient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {V E : Type} [Fintype V] [DecidableEq V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local instance : IsManifold (sphereProductModel (Dart E)) ∞ (Dart E → UnitSphere) := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : Dart E, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : Dart E ↦ 𝓡 2) (M := fun _ : Dart E ↦ UnitSphere)

/-- Full Fredholm index one at every original isolated native orbit.
The base product is the same named choice projected by the original
base regularity theorem; the proper sections are the exact retained ones.
No global quotient topology, new weight, or unrelated chart is chosen. -/
theorem ordinaryStage_isolated_fullIndex_one
    {axes : Dart E → Vec3} {ε : ℝ} {F : TrineKleinHilbertHeightFamily ε}
    {aL : JainFirst.Analysis.HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
    {δ : ℝ} (hw : StageWeight G φ P δ) (hRegular : RetainedRegular G φ P hw)
    {gap : HamiltonianChord (F.data aL) globalTrine globalEquators → ℝ}
    (hAcc : PairRegularityAcceptance (F.data aL) ambientForm_nondegenerate
      (trineArcBrane false) (trineArcBrane true) 4 δ (chordFlow (F.data aL) 0) gap)
    (hOff : ∀ (input output : HamiltonianChord (F.data aL) globalTrine globalEquators)
      (u : Strip (F.data aL) input output), u.Nonstationary → Nonempty (TrineSpatialOffCenterRegularity u δ)) :
    (∀ (i o : mixedStageChord G (P.data ∅) ∅) (u : Strip (P.data ∅) i o) (hu : u.Nonstationary),
      IsOpen (Set.singleton (stripPoint (P.data ∅) i o ⟨u, hu⟩) : Set (StripModuli i o)) →
      let Q := retainedBaseProductChoice G φ F aL P hAcc hOff i o u
      (fderiv ℝ Q.chart.sectionMap Q.center).IsFredholm ∧
        (fderiv ℝ Q.chart.sectionMap Q.center).index = 1) ∧
    (∀ (s : Finset E) (hs : s ≠ ∅) (i o : mixedStageChord G (P.data s) s)
      (u : Strip (P.data s) i o) (hu : u.Nonstationary),
      IsOpen (Set.singleton (stripPoint (P.data s) i o ⟨u, hu⟩) : Set (StripModuli i o)) →
      (selectedSection G φ P hw hs u).linearization.IsFredholm ∧
        (selectedSection G φ P hw hs u).linearization.index = 1) := by
  constructor
  · intro i o u hu hIso
    exact RetainedBaseProductChoice.isolated_index_one_of_pairAcceptance G φ F aL P
      hAcc hOff (retainedBaseProductChoice G φ F aL P hAcc hOff i o u) hu hIso
  · intro s hs i o u hu hIso
    exact ⟨(selectedSection_fredholm G φ P hw hs u).1,
      selectedStage_index_one_of_isolated G φ P hw hs u hu (hRegular s hs i o u hu) hIso⟩

end JainFirst.Pairwise.NativeStageIsolatedIndexAllStages

/-- info: 'JainFirst.Pairwise.NativeStageIsolatedIndexAllStages.ordinaryStage_isolated_fullIndex_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeStageIsolatedIndexAllStages.ordinaryStage_isolated_fullIndex_one
