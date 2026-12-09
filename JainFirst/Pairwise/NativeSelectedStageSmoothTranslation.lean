module

public import JainFirst.Pairwise.NativeSelectedStageSmoothObservationData
public import JainFirst.Pairwise.NativeSelectedStageActualShiftDerivative
public import JainFirst.Unconditional.StageRegularity.Main.AllStrips
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all Mathlib.Basic.Real.Basic

/-! Joint smooth local translation on the original retained regular zeros. -/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedStageSmooth

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedTranslation
open JainFirst.Unconditional.StageRegularity JainFirst.Pairwise.NativeSelectedStageShift

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

private theorem action_of_finite_data
    {X Y M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace M]
    {f : X → Y} {D : X →L[ℝ] Y} {U : Set X} {hzero : f 0 = 0}
    {physical : X → M} {Actual : M → Prop} {shift : ℝ → M → M}
    (hDim : FiniteDimensional ℝ D.ker)
    (data : SmoothZeroObservationData f D U hzero physical Actual shift) :
    Nonempty (SmoothRegionalZeroAction f D U hzero physical shift) := by
  let : FiniteDimensional ℝ D.ker := hDim
  exact exists_smoothRegionalZeroAction data

private def actionCentreCurve
    {X Y M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace M]
    {f : X → Y} {D : X →L[ℝ] Y} {U : Set X} {hzero : f 0 = 0}
    {physical : X → M} {shift : ℝ → M → M}
    (T : SmoothRegionalZeroAction f D U hzero physical shift) : ℝ → X :=
  fun a ↦ (T.chart.symm (T.action (a,0))).val

private theorem actionCentreCurve_eq_lift
    {X Y M : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] [TopologicalSpace M]
    {f : X → Y} {D : X →L[ℝ] Y} {U : Set X} {hzero : f 0 = 0}
    {physical : X → M} {Actual : M → Prop} {shift : ℝ → M → M}
    (data : SmoothZeroObservationData f D U hzero physical Actual shift)
    (T : SmoothRegionalZeroAction f D U hzero physical shift) (lift : ℝ → X)
    (hLift : ∀ᶠ a in 𝓝 (0 : ℝ), lift a ∈ U ∧
      physical (lift a) = shift a (physical 0) ∧ f (lift a) = 0) :
    actionCentreCurve T =ᶠ[𝓝 (0 : ℝ)] lift := by
  have hDomain : ∀ᶠ a in 𝓝 (0 : ℝ), (a,(0 : D.ker)) ∈ T.domain :=
    (continuous_id.prodMk continuous_const).continuousAt.preimage_mem_nhds
      (T.domain_open.mem_nhds T.domain_zero)
  have hShift : Continuous (fun a : ℝ ↦ shift a (physical 0)) :=
    data.shift_continuous.comp (continuous_id.prodMk continuous_const)
  have hShiftZero : shift 0 (physical 0) ∈ data.inverseWindow := by
    rw [data.shift_zero]
    exact data.inverseWindow_zero
  have hWindow : ∀ᶠ a in 𝓝 (0 : ℝ), shift a (physical 0) ∈ data.inverseWindow :=
    hShift.continuousAt.preimage_mem_nhds (data.inverseWindow_open.mem_nhds hShiftZero)
  have h0U : (0 : X) ∈ U :=
    data.zeroCoordinates.neighborhood_subset data.zeroCoordinates.neighborhood_zero
  filter_upwards [hDomain,hWindow,hLift] with a ha hO hf
  let target : {m : M // m ∈ data.inverseWindow ∧ Actual m} :=
    ⟨shift a (physical 0),hO,data.shift_actual a (physical 0) (data.regional_actual 0 h0U hzero)⟩
  have hTarget := data.inverse_spec target
  have hRegion : actionCentreCurve T a ∈ U :=
    T.source_region _ (T.chart.map_target (T.base_target (T.action_mem _ ha)))
  have hZero : f (actionCentreCurve T a) = 0 := (T.chart.symm (T.action (a,0))).property
  have hOrigin : (T.chart.symm (0 : D.ker)).val = (0 : X) :=
    congrArg Subtype.val T.inverse_zero
  have hMap : physical (actionCentreCurve T a) = target.val := by
    have h := T.physical_shift (a,0) ha
    change physical (actionCentreCurve T a) = shift a (physical (T.chart.symm 0).val) at h
    rw [hOrigin] at h
    exact h
  exact (hTarget.2.2.2 (actionCentreCurve T a) hRegion hMap hZero).symm.trans
    (hTarget.2.2.2 (lift a) hf.1 hf.2.1 hf.2.2)

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Maps" => C(Square,Pt)

local instance smoothTranslationExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance smoothTranslationManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- Full local translation at the supplied original section: the joint
smooth partial action has the original physical shifts and all local
group laws, and its centre curve is exactly the retained named lift with
exactly the retained represented orbit as tangent. -/
def SelectedSmoothTranslationAt
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {stage : Finset E} (hs : stage ≠ ∅) {i o : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) i o) : Prop :=
  let C := selectedSection G φ P hw hs u
  ∃ T : SmoothRegionalZeroAction C.chart.sectionMap C.linearization C.chart.region
      C.chart_centre.2.2 C.chart.map compactStripShift,
    let curve := fun a : ℝ ↦ (T.chart.symm (T.action (a,0))).val
    curve =ᶠ[𝓝 (0 : ℝ)] selectedShiftLift G φ P hw hs u ∧
      HasDerivAt curve (selectedOrbit G φ P hw hs u) 0

/-- The SAME retained regular section admits the full joint C∞ local
translation action. No ambient Sobolev translation action, geometric
replacement section, smaller weight or native-zero premise is supplied. -/
theorem selectedSection_smoothLocalTranslation
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    {stage : Finset E} (hs : stage ≠ ∅) {i o : mixedStageChord G (P.data stage) stage}
    (u : Strip (P.data stage) i o)
    (hOn : Surjective (selectedSection G φ P hw hs u).linearization) :
    SelectedSmoothTranslationAt G φ P hw hs u := by
  let C := selectedSection G φ P hw hs u
  obtain ⟨hDim,⟨data⟩⟩ := exists_selectedSmoothObservationData G φ P hw hs u hOn
  obtain ⟨T⟩ := action_of_finite_data hDim data
  have hLift : ∀ᶠ a in 𝓝 (0 : ℝ), selectedShiftLift G φ P hw hs u a ∈ C.chart.region ∧
      C.chart.map (selectedShiftLift G φ P hw hs u a) = compactStripShift a (C.chart.map 0) ∧
      C.chart.sectionMap (selectedShiftLift G φ P hw hs u a) = 0 := by
    filter_upwards [selectedShiftLift_eventually G φ P hw hs u] with a ha
    refine ⟨ha.1,?_,ha.2.2⟩
    rw [C.chart_centre.2.1]
    exact ha.2.1
  have hCurve := actionCentreCurve_eq_lift data T (selectedShiftLift G φ P hw hs u) hLift
  exact ⟨T,hCurve,(selectedShiftLift_hasDerivAt G φ P hw hs u).congr_of_eventuallyEq hCurve⟩

/-- The original selected member's proved all-strip regularity supplies
the full action at every retained section, stationary or nonstationary,
without choosing the family, weight, section or lift again. -/
theorem selectedMember_smoothLocalTranslation
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : JainFirst.Analysis.HilbertParameters}
    (P : OrdinaryStageFamily G φ axes F aL) {δ : ℝ} (hw : StageWeight G φ P δ)
    (hRegular : AllStripsRegular G φ P hw) :
    ∀ (stage : Finset E) (hs : stage ≠ ∅) (i o : mixedStageChord G (P.data stage) stage)
      (u : Strip (P.data stage) i o), SelectedSmoothTranslationAt G φ P hw hs u := by
  intro stage hs i o u
  exact selectedSection_smoothLocalTranslation G φ P hw hs u (hRegular stage hs i o u)

end JainFirst.Pairwise.NativeSelectedStageSmooth
