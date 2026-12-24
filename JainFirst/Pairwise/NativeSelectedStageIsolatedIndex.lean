module

public import JainFirst.Pairwise.NativeSelectedStageRegularIsolation
public import JainFirst.Pairwise.NativeSelectedStageNativeSlice
public import JainFirst.Pairwise.NativeSelectedStageEnergyBound
public import JainFirst.Native.StripForwardPhaseSlice
public import JainFirst.Floer.IsolatedStripCore
public import JainFirst.Floer.StripOrbitEnergy
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Pairwise.NativeSelectedStageSmoothZeroCoordinates

/-!
# The actual index and energy of every selected isolated orbit

The forward phase slice consists of all regional zeros of the unchanged
retained section. Its continuous injective realization in the original
native translation quotient makes an isolated orbit an isolated nonlinear
slice zero. At a regular member, its full retained derivative therefore
has index one.

Together with regular index-one isolation this identifies the complete
original isolated carrier with the actual retained index-one carrier.
The fixed-index energy theorem then bounds every original isolated strip,
uniformly over all nonempty stages and full ordered end chords. No index
filter, prescribed energy cutoff, compactness or strip-finiteness premise
is introduced.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Pairwise.NativeSelectedStageQuotient

open JainFirst.Floer JainFirst.NativeInterface.V2
open JainFirst.Floer.SplitProduct
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.SelectedTranslation
open JainFirst.Unconditional.StageRegularity

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1600000
set_option synthInstance.maxHeartbeats 180000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => D → UnitSphere

local instance selectedStageIsolatedIndexExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance selectedStageIsolatedIndexManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- Isolation in the original native quotient forces full index one
for the same retained surjective derivative. -/
theorem selectedStage_index_one_of_isolated
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {stage : Finset E} (hs : stage ≠ ∅) {i o : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) i o) (hn : u.Nonstationary)
    (hSurj : Surjective (selectedSection G φ P hw hs u).linearization)
    (hIsolated : IsOpen ({stripPoint (P.data stage) i o ⟨u, hn⟩} :
      Set (Floer.StripModuli i o))) :
    (selectedSection G φ P hw hs u).linearization.index = 1 := by
  let C := selectedSection G φ P hw hs u
  let : CompleteSpace (StripW1p δ C.planes 4) := Submodule.topologicalClosure.completeSpace _
  obtain ⟨Q, N, hN, hN₀, hNQ, q, hq, hqInj, hq₀⟩ :=
    exists_selectedStage_nativeForwardSlice G φ P hw hs u hn
  have hSmooth : ContDiffOn ℝ ∞ C.chart.sectionMap C.chart.region :=
    NativeSelectedStageSmooth.realized_section_smooth C.chart C.realized
  have hSec : ContDiffOn ℝ 1 C.chart.sectionMap N :=
    (hSmooth.mono (hNQ.trans Q.window_region)).of_le (by simp)
  have hIso : IsOpen ({q ⟨⟨0, map_zero Q.slice⟩, hN₀, C.chart_centre.2.2⟩} :
      Set (Floer.StripModuli i o)) := by
    rw [hq₀ hN₀]
    exact hIsolated
  exact JainFirst.Native.StripAnalysis.stripIndex_eq_one_of_forward_slice
    hN hN₀ hSec C.chart_centre.2.2 Q.slice C.linearization C.hasFDerivAt
    (selectedOrbit G φ P hw hs u) Q.slice_normalized
    (selectedOrbit_linearization G φ P hw hs u)
    (selectedSection_fredholm G φ P hw hs u).1 hSurj q hq hqInj hIso

/-- On the selected regular member, the full original isolated native
orbits are exactly those with retained full Fredholm index one. -/
theorem retainedRegular_selectedStage_isolated_iff_index_one
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    (hRegular : RetainedRegular G φ P hw)
    {stage : Finset E} (hs : stage ≠ ∅) {i o : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) i o) (hn : u.Nonstationary) :
    IsOpen ({stripPoint (P.data stage) i o ⟨u, hn⟩} : Set (Floer.StripModuli i o)) ↔
      (selectedSection G φ P hw hs u).linearization.index = 1 :=
  ⟨selectedStage_index_one_of_isolated G φ P hw hs u hn (hRegular stage hs i o u hn),
    retainedRegular_selectedStage_isolated_of_index_one G φ P hw hRegular hs u hn⟩

/-- One nonnegative bound applies to the actual physical energies of
every original isolated strip of the same regular member, before choosing
any nonempty stage, full chord pair or strip. -/
theorem retainedRegular_selectedStage_isolated_uniform_energy_bound
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    (hRegular : RetainedRegular G φ P hw) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (stage : Finset E) (_hs : stage ≠ ∅)
      (i o : mixedStageChord G (P.data stage) stage) (u : Strip (P.data stage) i o)
      (hn : u.Nonstationary),
      IsOpen ({stripPoint (P.data stage) i o ⟨u, hn⟩} : Set (Floer.StripModuli i o)) →
        u.energy ≤ B := by
  obtain ⟨B, hB, hBound⟩ := nativeSelectedStage_fixedIndex_uniform_energy_bound G φ P hw 1
  refine ⟨B, hB, ?_⟩
  intro stage hs i o u hn hIsolated
  apply hBound stage hs i o u
  have hD : fderiv ℝ (selectedSection G φ P hw hs u).chart.sectionMap 0 =
      (selectedSection G φ P hw hs u).linearization :=
    (selectedSection G φ P hw hs u).hasFDerivAt.fderiv
  rw [hD]
  exact selectedStage_index_one_of_isolated G φ P hw hs u hn (hRegular stage hs i o u hn) hIsolated

/-- The bound is on the complete native quotient carrier used by the
counts themselves, with no choice of a smaller index-one subcarrier. -/
theorem retainedRegular_selectedStage_isolated_quotient_uniform_energy_bound
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    (hRegular : RetainedRegular G φ P hw) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (stage : Finset E), stage ≠ ∅ →
      ∀ (i o : mixedStageChord G (P.data stage) stage) (q : IsolatedStrip i o),
        q.val.energy ≤ B := by
  obtain ⟨B, hB, hBound⟩ :=
    retainedRegular_selectedStage_isolated_uniform_energy_bound G φ P hw hRegular
  refine ⟨B, hB, ?_⟩
  intro stage hs i o q
  obtain ⟨u, hu⟩ := Quotient.exists_rep q.val
  have hIso : IsOpen ({stripPoint (P.data stage) i o u} : Set (Floer.StripModuli i o)) := by
    change IsOpen ({(Quotient.mk _ u : Floer.StripModuli i o)} : Set _)
    rw [hu]
    exact q.property
  rw [← hu, StripModuli.energy_mk]
  exact hBound stage hs i o u.val u.property hIso

/-- Every two elements of the original same-ended isolated carrier
have the same physical energy at the selected regular proper stage. -/
theorem retainedRegular_selectedStage_isolated_energy_eq
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    (hRegular : RetainedRegular G φ P hw)
    {stage : Finset E} (hs : stage ≠ ∅) {i o : mixedStageChord G (P.data stage) stage}
    (q r : IsolatedStrip i o) : q.val.energy = r.val.energy := by
  obtain ⟨u, hu⟩ := Quotient.exists_rep q.val
  obtain ⟨v, hv⟩ := Quotient.exists_rep r.val
  have hq : IsOpen ({stripPoint (P.data stage) i o u} : Set (Floer.StripModuli i o)) := by
    change IsOpen ({(Quotient.mk _ u : Floer.StripModuli i o)} : Set _)
    rw [hu]
    exact q.property
  have hr : IsOpen ({stripPoint (P.data stage) i o v} : Set (Floer.StripModuli i o)) := by
    change IsOpen ({(Quotient.mk _ v : Floer.StripModuli i o)} : Set _)
    rw [hv]
    exact r.property
  have hU := selectedStage_index_one_of_isolated G φ P hw hs u.val u.property
    (hRegular stage hs i o u.val u.property) hq
  have hV := selectedStage_index_one_of_isolated G φ P hw hs v.val v.property
    (hRegular stage hs i o v.val v.property) hr
  rw [← hu, ← hv, StripModuli.energy_mk, StripModuli.energy_mk]
  apply nativeSelectedStage_chart_fixedIndex_energy_eq G φ P hw hs u.val v.val
  have hDu : fderiv ℝ (selectedSection G φ P hw hs u.val).chart.sectionMap 0 =
      (selectedSection G φ P hw hs u.val).linearization :=
    (selectedSection G φ P hw hs u.val).hasFDerivAt.fderiv
  have hDv : fderiv ℝ (selectedSection G φ P hw hs v.val).chart.sectionMap 0 =
      (selectedSection G φ P hw hs v.val).linearization :=
    (selectedSection G φ P hw hs v.val).hasFDerivAt.fderiv
  rw [hDu, hDv, hU, hV]

end JainFirst.Pairwise.NativeSelectedStageQuotient
