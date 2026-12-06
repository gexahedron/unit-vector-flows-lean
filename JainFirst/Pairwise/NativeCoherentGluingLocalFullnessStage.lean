module

public import JainFirst.Native.StripChartIndexTwoRealCoordinate
public import JainFirst.Pairwise.NativeSelectedStageNativeQuotientCoverage
public import JainFirst.Unconditional.StageGluing.Recovery.General
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.NativeInterface.V2.Strips

/-!
# Local fullness of the same ordinary-stage native gluing maps

At a proper stage the quotient chart restricts the retained selected
section. Its full Fredholm index is therefore the index of that exact
section; it is not transferred between independently selected charts.
Index two gives a real coordinate, and continuity plus injectivity of the
literal correction family's native quotient map gives local fullness.

The all-stage application additionally requires the base-stage chart/index
attachment. The published base quotient-coverage theorem alone erases
the relation to the retained product section, so it does not supply that
attachment. No claim about the full all-stage blueprint action follows
from the proper-stage theorem alone.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Pairwise.NativeCoherentGluingLocalFullness

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedSection
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.StageGluing.Recovery
open JainFirst.Unconditional.StageGluing.BaseCorrection

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 180000
set_option linter.unusedSectionVars false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => D → UnitSphere
local notation "B₀" => graphBranes G φ JainFirst.Floer.V2.Label.vertex

local instance localFullnessStageExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance localFullnessStageManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- A real coordinate in the original proper-stage native quotient,
derived from the index of its retained selected section. -/
theorem selectedStage_exists_realCoordinate_of_index_two
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
    {δ : ℝ} (hw : StageWeight G φ P δ) (hRegular : AllStripsRegular G φ P hw)
    {stage : Finset E} (hs : stage ≠ ∅) {i o : mixedStageChord G (P.data stage) stage}
    (u : JainFirst.Floer.Strip (P.data stage) i o) (hn : u.Nonstationary)
    (hIndex : (selectedSection G φ P hw hs u).linearization.index = 2) :
    ∃ e : OpenPartialHomeomorph (StripModuli i o) ℝ,
      stripPoint (P.data stage) i o ⟨u, hn⟩ ∈ e.source ∧
      e (stripPoint (P.data stage) i o ⟨u, hn⟩) = 0 := by
  let C := selectedSection G φ P hw hs u
  obtain ⟨_, _, N, c, _, hN0, _, hc, _, hReal, _, _, hZero, _⟩ :=
    NativeSelectedStageCoverage.selectedMember_nativeQuotientCharts G φ P hw hRegular
      stage hs i o u hn
  have h0 : (0 : StripW1p δ c.planes 4) ∈ c.region := by
    rw [hc]
    exact hN0
  have hMap : c.map 0 = u.map := by
    rw [hc]
    exact C.chart_centre.2.1
  have hFull : (fderiv ℝ c.sectionMap 0).index = 2 := by
    rw [hc]
    change (fderiv ℝ C.chart.sectionMap 0).index = 2
    have hDerivative : HasFDerivAt C.chart.sectionMap C.linearization 0 := C.hasFDerivAt
    rw [hDerivative.fderiv]
    exact hIndex
  exact c.exists_realCoordinate_at_strip_of_full_index_two hReal u hn hMap h0 hZero hFull

variable {G φ}

/-- The literal native quotient map of a supplied correction family on
one later open ray. Proof arguments restrict that family; no zero, frame,
weight, recovery or original endpoint chord is selected again. -/
def stageNativeQuotientRay
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
    {δ : ℝ} {hw : StageWeight G φ P δ} (C : StageCorrectionFamily P hw)
    (b : AllStageBrokenConfigurations G φ P) (N : ℝ) (hN : C.threshold ≤ N)
    (hNon : ∀ r : Ioi N, (C.nativeStrip b r.val (hN.trans r.property.le)).Nonstationary) :
    Ioi N → StripModuli b.input b.output :=
  fun r ↦ stripPoint (P.data b.stage) b.input b.output
    ⟨C.nativeStrip b r.val (hN.trans r.property.le), hNon r⟩

/-- Every open interval in the neck ray has a neighbourhood image at each
of its points, for every proper-stage member of the complete carrier. -/
theorem stageCorrection_proper_localFullness
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
    {δ : ℝ} {hw : StageWeight G φ P δ} (C : StageCorrectionFamily P hw)
    (hRegular : AllStripsRegular G φ P hw)
    (b : AllStageBrokenConfigurations G φ P) (hb : b.stage ≠ ∅)
    (N : ℝ) (hN : C.threshold ≤ N)
    (hNon : ∀ r : Ioi N, (C.nativeStrip b r.val (hN.trans r.property.le)).Nonstationary)
    (hContinuous : Continuous (stageNativeQuotientRay C b N hN hNon))
    (hInjective : Injective (stageNativeQuotientRay C b N hN hNon))
    (hIndex : ∀ r : Ioi N,
      (selectedSection G φ P hw hb (C.nativeStrip b r.val (hN.trans r.property.le))).linearization.index = 2)
    (r : Ioi N) {J : Set (Ioi N)} (hJ : J ∈ 𝓝 r) :
    stageNativeQuotientRay C b N hN hNon '' J ∈
      𝓝 (stageNativeQuotientRay C b N hN hNon r) := by
  obtain ⟨e, he, _⟩ := selectedStage_exists_realCoordinate_of_index_two G φ P hw hRegular hb
    (C.nativeStrip b r.val (hN.trans r.property.le)) (hNon r) (hIndex r)
  exact NativeCurveLocalFullness.subtype_image_mem_nhds_of_realCoordinate isOpen_Ioi
    hContinuous hInjective r e he hJ

/-- For the same proper-stage gluing map the whole ray is homeomorphic
to an open subset of the original quotient. This gives local openness,
without asserting that every strip approaching a broken face is covered. -/
theorem stageCorrection_proper_isOpenEmbedding
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} {P : OrdinaryStageFamily G φ axes F aL}
    {δ : ℝ} {hw : StageWeight G φ P δ} (C : StageCorrectionFamily P hw)
    (hRegular : AllStripsRegular G φ P hw)
    (b : AllStageBrokenConfigurations G φ P) (hb : b.stage ≠ ∅)
    (N : ℝ) (hN : C.threshold ≤ N)
    (hNon : ∀ r : Ioi N, (C.nativeStrip b r.val (hN.trans r.property.le)).Nonstationary)
    (hContinuous : Continuous (stageNativeQuotientRay C b N hN hNon))
    (hInjective : Injective (stageNativeQuotientRay C b N hN hNon))
    (hIndex : ∀ r : Ioi N,
      (selectedSection G φ P hw hb (C.nativeStrip b r.val (hN.trans r.property.le))).linearization.index = 2) :
    IsOpenEmbedding (stageNativeQuotientRay C b N hN hNon) := by
  apply NativeCurveLocalFullness.isOpenEmbedding_of_realCoordinates isOpen_Ioi hContinuous hInjective
  intro r
  obtain ⟨e, he, _⟩ := selectedStage_exists_realCoordinate_of_index_two G φ P hw hRegular hb
    (C.nativeStrip b r.val (hN.trans r.property.le)) (hNon r) (hIndex r)
  exact ⟨e, he⟩

end JainFirst.Pairwise.NativeCoherentGluingLocalFullness
