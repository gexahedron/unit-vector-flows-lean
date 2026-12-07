module

public import JainFirst.Analysis.SmoothLocalActionFromObservations
public import JainFirst.Analysis.FiniteAveragedStripObservations
import all JainFirst.Analysis.FiniteAveragedStripObservations
public import JainFirst.Pairwise.NativeSelectedStageSmoothZeroCoordinates
public import JainFirst.Pairwise.NativeSelectedStageSmoothMoments
public import JainFirst.Pairwise.NativeSelectedStageSmoothNativeZero
public import JainFirst.Pairwise.NativeCompletedPhysicalQuotient
import all JainFirst.Unconditional.SelectedSection.Interfaces
import all Mathlib.Basic.Real.Basic

/-!
# Actual smooth observation data for the retained selected section

Regular-zero coordinates, finitely many actual interior moments, native
recovery of every regional zero and the accepted actual inverse supply
the generic observation-data interface. The supplied family, weight,
section, full chord paths and literal physical maps are unchanged. No
local action, coordinate homeomorphism or smooth ambient shift is assumed.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeBaseStageCoverage

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.OrdinaryStage
open JainFirst.Unconditional.SelectedWeight JainFirst.Pairwise.NativeSelectedStageInverse
open JainFirst.Unconditional.SelectedEndJets JainFirst.Pairwise.NativeSelectedStageSmooth

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "σ" => sphereProductForm D
local notation "Pt" => D → UnitSphere
local notation "Fibre" => D → EuclideanSpace ℝ (Fin 2)
local notation "Square" => ChordInterval × ChordInterval
local notation "Maps" => C(Square, Pt)

local instance smoothObservationDataExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

local instance smoothObservationDataManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- Pass the finite-kernel witness explicitly before expanding the
selected section's dependent plane aliases. -/
private theorem finiteObservations_of_finite
    {B H M : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    [TopologicalSpace H] {I : ModelWithCorners ℝ B H}
    [MetricSpace M] [ChartedSpace H M] {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ B}
    (T : SpatialStripTube I (M := M) δ planes) (hδ : 0 ≤ δ)
    (K : Submodule ℝ (StripW1p δ planes 4)) (hDim : FiniteDimensional ℝ K) :
    ∃ tests : Finset (InteriorStripObservation B), ∃ R : (tests → ℝ) →L[ℝ] K,
      ∀ k : K, R (fun j : tests ↦ j.val.functional T (k : StripW1p δ planes 4)) = k := by
  let : FiniteDimensional ℝ K := hDim
  exact exists_finite_averagedStrip_reconstruction T hδ K

/-- Actual finite smooth observation data of an arbitrary completed physical
section, including the original base section. Neither a smooth action nor an
inverse on the native quotient is supplied as a hypothesis. -/
theorem exists_completedSmoothObservationData
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ rate : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (hδ : 0 < δ) (hRate : δ < rate)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hEnds : AmbientEndJets G A stage i o rate)
    (hFred : C.linearization.IsFredholm) (hOn : Surjective C.linearization) :
    FiniteDimensional ℝ C.linearization.ker ∧
      Nonempty (SmoothZeroObservationData C.chart.sectionMap C.linearization C.chart.region
        C.chart_centre.2.2 C.chart.map
        (fun m ↦ ∃ v : Strip A i o, v.map = m) compactStripShift) := by
  classical
  let State := StripW1p δ C.planes 4
  obtain ⟨hDim, ⟨Z⟩⟩ := exists_completed_regularZeroCoordinates G φ C hFred hOn
  obtain ⟨tests, R, hR⟩ :=
    finiteObservations_of_finite C.tube hδ.le C.linearization.ker hDim
  let linearTests : State →L[ℝ] (tests → ℝ) :=
    ContinuousLinearMap.pi (fun j : tests ↦ j.val.functional C.tube)
  let read : State →L[ℝ] C.linearization.ker := R.comp linearTests
  have hReadKernel : ∀ k : C.linearization.ker, read (k : State) = k := by
    intro k
    exact hR k
  let observations (j : tests) : PhysicalMoment C (j.val.functional C.tube) :=
    Classical.choice (exists_physicalMoment G φ C j.val.β j.val.smooth
      j.val.compactSupport j.val.support_subset j.val.covector)
  let N : Set State := C.chart.region ∩ ⋂ j : tests, (observations j).window
  have hN : IsOpen N := C.tube.region_isOpen.inter
    (isOpen_iInter_of_finite (fun j : tests ↦ (observations j).window_open))
  have hN₀ : (0 : State) ∈ N :=
    ⟨C.tube.zero_mem_region, mem_iInter.mpr (fun j ↦ (observations j).window_zero)⟩
  let observation (m : Maps) : C.linearization.ker :=
    R (fun j : tests ↦ (observations j).observation m)
  have hObservationRead (b : State) (hb : b ∈ N) :
      observation (C.chart.map b) = read b := by
    apply congrArg R
    funext j
    exact (observations j).reads_linear b (mem_iInter.mp hb.2 j)
  let moments (q : ℝ × State) : C.linearization.ker :=
    observation (compactStripShift q.1 (C.chart.map q.2))
  have hMomentPi : ContDiffOn ℝ ∞
      (fun q : ℝ × State ↦ fun j : tests ↦
        (observations j).observation (compactStripShift q.1 (C.chart.map q.2)))
      (ball (0 : ℝ) 1 ×ˢ C.chart.region) :=
    contDiffOn_pi.mpr (fun j : tests ↦ (observations j).shifted_smooth)
  have hMoments : ContDiffOn ℝ ∞ moments (ball (0 : ℝ) 1 ×ˢ C.chart.region) := by
    change ContDiffOn ℝ ∞
      (R ∘ (fun q : ℝ × State ↦ fun j : tests ↦
        (observations j).observation (compactStripShift q.1 (C.chart.map q.2))))
      (ball (0 : ℝ) 1 ×ˢ C.chart.region)
    have hRCont : ContDiff ℝ ∞ (R : (tests → ℝ) → C.linearization.ker) :=
      ContinuousLinearMap.contDiff (𝕜 := ℝ) (E := tests → ℝ) (F := C.linearization.ker)
        (n := ∞) R
    exact hRCont.comp_contDiffOn hMomentPi
  obtain ⟨O, hO, huO, recover, hRecover, hRecover₀, hRecoverSpec⟩ :=
    exists_completedPhysicalSection_actualWeightedInverse G φ u hδ.le hRate C hFred hEnds
  refine ⟨hDim, ⟨{
    zeroCoordinates := Z
    read := read
    read_kernel := hReadKernel
    physical_continuous := C.tube.continuousOn_map
    regional_actual := fun b hb hz ↦ exists_nativeStrip_of_completedPhysicalZero G φ C hδ hH b hb hz
    shift_continuous := continuous_compactStripShift
    shift_zero := compactStripShift_zero
    shift_add := fun a b m ↦ (compactStripShift_add a b m).symm
    shift_actual := ?_
    inverseWindow := O
    inverseWindow_open := hO
    inverseWindow_zero := ?_
    inverse := recover
    inverse_continuous := hRecover
    inverse_zero := ?_
    inverse_spec := hRecoverSpec
    observationWindow := N
    observationWindow_open := hN
    observationWindow_zero := hN₀
    observationWindow_region := inter_subset_left
    observation := observation
    observation_read := hObservationRead
    moments := moments
    moments_smooth := hMoments
    moments_physical := fun _ _ _ ↦ rfl }⟩⟩
  · intro a m hm
    obtain ⟨v, hv⟩ := hm
    refine ⟨v.longitudinalShift a, ?_⟩
    rw [Strip.longitudinalShift_map, hv]
  · rw [C.chart_centre.2.1]
    exact huO
  · intro m hm
    exact hRecover₀ m (hm.trans C.chart_centre.2.1)

end JainFirst.Pairwise.NativeBaseStageCoverage

/-- info: 'JainFirst.Pairwise.NativeBaseStageCoverage.exists_completedSmoothObservationData' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeBaseStageCoverage.exists_completedSmoothObservationData
