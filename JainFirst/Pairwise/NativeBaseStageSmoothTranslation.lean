module

public import JainFirst.Pairwise.NativeBaseStageSmoothObservationData
public import JainFirst.Pairwise.NativeBaseStageNearbyShiftOrbits
public import JainFirst.Pairwise.NativeSelectedStageActualShiftDerivative
import all JainFirst.Pairwise.NativeSelectedStageActualShiftDerivative
public import JainFirst.Pairwise.NativeCompletedPhysicalQuotient
import all JainFirst.Pairwise.NativeSelectedStageActualShiftLift
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all JainFirst.Floer.V4.PairExistence.SpatialStripSectionChart
import all JainFirst.Floer.V4.PairExistence.StationarySphereFrameNorm
import all Mathlib.Basic.Real.Basic

/-! Joint smooth local translation on the original retained regular zeros. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeBaseStageCoverage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight JainFirst.Unconditional.SelectedTranslation
open JainFirst.Unconditional.StageRegularity JainFirst.Pairwise.NativeSelectedStageShift
open JainFirst.Unconditional.SelectedEndJets JainFirst.Pairwise.NativeSelectedStageInverse
open JainFirst.Pairwise.NativeSelectedStageQuotient JainFirst.Pairwise.NativeSelectedStageSmooth

set_option maxHeartbeats 4800000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 512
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
local notation "σ" => sphereProductForm D
local notation "Pt" => (D → UnitSphere)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Maps" => C(Square,Pt)

local instance smoothTranslationExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance smoothTranslationManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- Construct the smooth action while retaining an already supplied phase,
its exact orbit and a physical shift lift differentiating to that orbit. -/
theorem exists_completedPhysicalSection_smoothAction_retainingPhase
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ rate : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (hδ : 0 < δ) (hRate : δ < rate)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hEnds : AmbientEndJets G A stage i o rate)
    (hFred : C.linearization.IsFredholm) (hOn : Surjective C.linearization)
    (orbit : StripW1p δ C.planes 4) (Q : ActualPhase C orbit)
    (f : ℝ → StripW1p δ C.planes 4)
    (hLift : ∀ᶠ a in 𝓝 (0 : ℝ), f a ∈ C.chart.region ∧
      C.chart.map (f a) = compactStripShift a u.map ∧ C.chart.sectionMap (f a) = 0)
    (hDerivative : HasDerivAt f orbit 0) :
    ∃ T : SmoothRegionalZeroAction C.chart.sectionMap C.linearization C.chart.region
        C.chart_centre.2.2 C.chart.map compactStripShift,
      HasDerivAt (fun a : ℝ ↦ (T.chart.symm (T.action (a,0))).val) orbit 0 ∧
      Nonempty (SmoothRegionalPhaseFixing T Q.slice) ∧
      ∃ N : Set (StripW1p δ C.planes 4), IsOpen N ∧ 0 ∈ N ∧ N ⊆ Q.window ∧
        ∀ b ∈ N, C.chart.sectionMap b = 0 →
          ∃ orbit : StripW1p δ C.planes 4,
            (orbit.val : (ℝ × ℝ) → (D → EuclideanSpace ℝ (Fin 2)) ×
                (D → EuclideanSpace ℝ (Fin 2)) × (D → EuclideanSpace ℝ (Fin 2)))
              =ᵐ[volume.restrict Floer.openStrip]
              stripJet δ (fun z ↦ C.chart.frame b z
                (mfderiv 𝓘(ℝ,ℝ × ℝ) (sphereProductModel D) (stripMap (C.chart.map b)) z (1,0))) ∧
            Q.slice orbit ≠ 0 ∧ (fderiv ℝ C.chart.sectionMap b) orbit = 0 := by
  let : CompleteSpace (StripW1p δ C.planes 4) := Submodule.topologicalClosure.completeSpace _
  let : CompleteSpace (StripW1p δ C.chart.planes 4) := Submodule.topologicalClosure.completeSpace _
  obtain ⟨hDim,⟨data⟩⟩ := exists_completedSmoothObservationData G φ (axes := axes) (A := A) (stage := stage)
    (i := i) (o := o) (u := u) (δ := δ) (rate := rate) C hδ hRate hH hEnds hFred hOn
  obtain ⟨T⟩ := action_of_finite_data hDim data
  have hPhysicalLift : ∀ᶠ a in 𝓝 (0 : ℝ), f a ∈ C.chart.region ∧
      C.chart.map (f a) = compactStripShift a (C.chart.map 0) ∧
      C.chart.sectionMap (f a) = 0 := by
    filter_upwards [hLift] with a ha
    refine ⟨ha.1,?_,ha.2.2⟩
    rw [C.chart_centre.2.1]
    exact ha.2.1
  have hCurve := actionCentreCurve_eq_lift data T f hPhysicalLift
  have hDeriv : HasDerivAt (fun a : ℝ ↦ (T.chart.symm (T.action (a,0))).val) orbit 0 :=
    hDerivative.congr_of_eventuallyEq hCurve
  obtain ⟨hFix,N,hN,hN0,hNQ,hNear⟩ :=
    exists_completedPhysicalSection_nearbyShiftOrbits G φ C hδ hRate hH hEnds orbit Q T hDeriv
  exact ⟨T,hDeriv,hFix,N,hN,hN0,hNQ,hNear⟩

end JainFirst.Pairwise.NativeBaseStageCoverage

/-- info: 'JainFirst.Pairwise.NativeBaseStageCoverage.exists_completedPhysicalSection_smoothAction_retainingPhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStageCoverage.exists_completedPhysicalSection_smoothAction_retainingPhase
