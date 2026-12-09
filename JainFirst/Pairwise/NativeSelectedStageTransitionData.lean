module

public import JainFirst.Pairwise.NativeSelectedStageRegularQuotient
public import JainFirst.Pairwise.NativeSelectedStageFiniteObservationKernels
public import JainFirst.Analysis.RegularQuotientObservationCoordinates
import all JainFirst.Unconditional.SelectedSection.Interfaces

/-! Native sliced quotient charts with the actual finite readout and
positive-slope phase needed on their full chart neighbourhoods. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedStageSmooth

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedTranslation JainFirst.Pairwise.NativeSelectedStageShift
open JainFirst.Pairwise.NativeSelectedStageQuotient JainFirst.Pairwise.NativeSelectedStageInverse

set_option autoImplicit false
set_option Elab.async false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 8000000
set_option synthInstance.maxHeartbeats 240000
set_option synthInstance.maxSize 512

variable {V E : Type} [Fintype V] [Fintype E] [DecidableEq E]
  (G : Graph V E) (φ : ∀ v, Fin 3 ≃ G.Incident v)

local notation "D" => Dart E
local notation "Pt" => (D → UnitSphere)
local notation "Fibre" => (D → EuclideanSpace ℝ (Fin 2))
local notation "Ambient" => (D → Vec3)
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Maps" => C(Square,Pt)
local notation "Features" => RoundGraphSpatialFeature E
local notation "σ" => sphereProductForm D
local notation "ι" => sphereProductInclusion D
local notation "ds" => ((1,0) : Point)

local instance transitionDataExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance transitionDataManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

section Data

variable {G φ}

/-- A chart of the original quotient equipped with its actual local
phase slice, original weighted representatives and compact readout. -/
structure ObservedNativeQuotient
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (centre : Floer.StripModuli i o) where
  model_finite : FiniteDimensional ℝ X
  chart : OpenPartialHomeomorph (Floer.StripModuli i o) X
  centre_mem : centre ∈ chart.source
  centre_zero : chart centre = 0
  rep : X → StripW1p δ C.planes 4
  rep_smooth : ContDiffOn ℝ ∞ rep chart.target
  nativeWindow : Set {v : Strip A i o // v.Nonstationary}
  nativeWindow_open : IsOpen nativeWindow
  phase : ℝ → Maps → ℝ
  phase_shift : ∀ a f, phase a f = phase 0 (compactStripShift a f)
  phase_deriv_pos : ∀ v ∈ nativeWindow, 0 < deriv (fun a ↦ phase a v.val.map) 0
  slice_injective : InjOn (stripPoint A i o) (nativeWindow ∩ {v | phase 0 v.val.map = 0})
  kernel : Point × Ambient → ℝ
  kernelSupport : Set Point
  kernel_smooth : ContDiff ℝ ∞ kernel
  kernelSupport_compact : IsCompact kernelSupport
  kernel_zero_off : ∀ z y, z ∉ kernelSupport → kernel (z,y) = 0
  phase_literal : ∀ a f, phase a f = stripShiftIntegral kernel ds (ι ∘ stripMap f) a
  observation : Maps → X
  representative :
    ∀ k ∈ chart.target, rep k ∈ C.chart.region ∧ C.chart.sectionMap (rep k) = 0 ∧
      ∃ v ∈ nativeWindow, C.chart.map (rep k) = v.val.map ∧ phase 0 v.val.map = 0 ∧
        chart.symm k = stripPoint A i o v ∧ observation v.val.map = k
  shifted_observation_smooth :
    ∀ {axes' : D → Vec3} {A' : StripData σ} {stage' : Finset E}
      {i' o' : mixedStageChord G A' stage'} {u' : Strip A' i' o'} {δ' : ℝ}
      (C' : CompletedPhysicalSection G φ axes' u' δ'),
      ContDiffOn ℝ ∞
        (fun q : ℝ × StripW1p δ' C'.planes 4 ↦
          observation (compactStripShift q.1 (C'.chart.map q.2)))
        (univ ×ˢ C'.chart.region)

end Data

section Assembly

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- View the observed quotient model through an explicitly typed
linearization on the supplied phase-slice space. -/
abbrev ObservedNativeQuotientAt
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (centre : Floer.StripModuli i o)
    (L : X →L[ℝ] Y) :=
  ObservedNativeQuotient (X := L.ker) C centre

private theorem exists_observedNativeQuotient_fromCoordinates
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (hδ : 0 ≤ δ)
    {centre : Floer.StripModuli i o} {L : X →L[ℝ] Y}
    (incl : X →L[ℝ] StripW1p δ C.planes 4) (hIncl : Injective incl)
    (N : Set {v : Strip A i o // v.Nonstationary}) (hN : IsOpen N)
    (phase : ℝ → Maps → ℝ)
    (hShift : ∀ a f, phase a f = phase 0 (compactStripShift a f))
    (hPos : ∀ v ∈ N, 0 < deriv (fun a ↦ phase a v.val.map) 0)
    (hInj : InjOn (stripPoint A i o) (N ∩ {v | phase 0 v.val.map = 0}))
    (K : Point × Ambient → ℝ) (S : Set Point) (hK : ContDiff ℝ ∞ K) (hS : IsCompact S)
    (hOff : ∀ z y, z ∉ S → K (z,y) = 0)
    (hLiteral : ∀ a f, phase a f = stripShiftIntegral K ds (ι ∘ stripMap f) a)
    (R : RegularQuotientCoordinates L centre (fun b q ↦
      incl b ∈ C.chart.region ∧ C.chart.sectionMap (incl b) = 0 ∧
        ∃ v ∈ N, C.chart.map (incl b) = v.val.map ∧ phase 0 v.val.map = 0 ∧
          q = stripPoint A i o v)) :
    Nonempty (ObservedNativeQuotientAt G φ C centre L) := by
  let : FiniteDimensional ℝ L.ker := R.kernel_finite
  let j : L.ker →L[ℝ] StripW1p δ C.planes 4 := incl.comp L.ker.subtypeL
  have hj : Injective j := hIncl.comp Subtype.val_injective
  obtain ⟨read,observe,W,hRead,hW,hW₀,_,hObs,hCross⟩ :=
    exists_regionalFiniteObservationReadout G φ C hδ j hj
  let readSlice := read.comp incl
  have hReadSlice (k : L.ker) : readSlice k.val = k := hRead k
  have hWindowZero : (0 : X) ∈ incl ⁻¹' W := by
    change incl 0 ∈ W
    rwa [map_zero]
  obtain ⟨E,hSub,hE₀,hZero,hE,hSmoothE,hWin⟩ :=
    exists_regularQuotientObservationCoordinates_inWindow R readSlice hReadSlice
      (hW.preimage incl.continuous) hWindowZero
  let chart := R.chart.trans E
  let rep (k : L.ker) := incl (R.rep (E.symm k))
  have hc : centre ∈ chart.source := by
    refine ⟨R.centre_mem,?_⟩
    change R.chart _ ∈ E.source
    rw [R.centre_coordinate]
    exact hE₀
  have hc₀ : chart centre = 0 := by
    change E (R.chart _) = 0
    rw [R.centre_coordinate,hZero]
  have hRep : ContDiffOn ℝ ∞ rep chart.target :=
    incl.contDiff.comp_contDiffOn
      (R.rep_smooth.comp (hSmoothE.mono (fun _ hk ↦ hk.1)) (fun _ hk ↦ hk.2))
  refine ⟨⟨R.kernel_finite,chart,hc,hc₀,rep,hRep,N,hN,phase,hShift,hPos,hInj,K,S,
    hK,hS,hOff,hLiteral,observe,?_,hCross⟩⟩
  intro k hk
  obtain ⟨hRegion,hZ,v,hv,hvMap,hPhase,hq⟩ := R.rep_spec (E.symm k) hk.2
  have hState : rep k ∈ W := hWin (E.symm k) (E.map_target hk.1)
  have hCoordinate : observe v.val.map = k := by
    rw [← hvMap,hObs _ hState]
    exact (hE (E.symm k)).symm.trans (E.right_inv hk.1)
  exact ⟨hRegion,hZ,v,hv,hvMap,hPhase,hq,hCoordinate⟩

end Assembly

/-- At every regular moving centre from the original
section, the native quotient has a genuine observed chart. Its model is
the exact normalized phase-restricted derivative kernel. -/
theorem exists_observedNativeQuotient_of_completedPhysicalSection
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (hn : u.Nonstationary)
    (hδ : 0 ≤ δ) (hFred : C.linearization.IsFredholm) (hOn : Surjective C.linearization)
    {orbit : StripW1p δ C.planes 4} (hOrbit : C.linearization orbit = 0)
    (Q : ActualPhase C orbit) (hInverse : HasActualWeightedInverse G φ C)
    (hRecovery : ∀ b ∈ Q.window, C.chart.sectionMap b = 0 →
      ∃ v : Strip A i o, v.map = C.chart.map b)
    (K : Point × Ambient → ℝ) (S : Set Point) (hK : ContDiff ℝ ∞ K) (hS : IsCompact S)
    (hOff : ∀ z y, z ∉ S → K (z,y) = 0)
    (hLiteral : ∀ a f, Q.phase a f = stripShiftIntegral K ds (ι ∘ stripMap f) a) :
    Nonempty (ObservedNativeQuotientAt (X := Q.slice.ker) G φ C
      (stripPoint A i o ⟨u,hn⟩) (C.linearization.comp Q.slice.ker.subtypeL)) := by
  let M := {v : Strip A i o // v.Nonstationary}
  let controls : Set M := {v | 0 < deriv (fun a ↦ Q.phase a v.val.map) 0}
  have hm : Continuous (fun v : M ↦ v.val.map) :=
    (show Continuous (fun v : Strip A i o ↦ v.map) from continuous_induced_dom).comp
      continuous_subtype_val
  have hControls : IsOpen controls :=
    isOpen_lt continuous_const
      (Q.phase_deriv_continuous.comp (continuous_const.prodMk hm))
  have hu : (⟨u,hn⟩ : M) ∈ controls := by
    change 0 < deriv (fun a ↦ Q.phase a u.map) 0
    rw [Q.phase_slope.deriv]
    exact zero_lt_one
  obtain ⟨N,hN,hNctrl,hInj,⟨R⟩⟩ :=
    exists_completedPhysicalSection_regularQuotient_atPhase G φ C hn hFred hOn hOrbit
      Q hInverse hRecovery controls hControls hu
  let A : Q.slice.ker →L[ℝ] _ := C.linearization.comp Q.slice.ker.subtypeL
  refine exists_observedNativeQuotient_fromCoordinates (X := Q.slice.ker) G φ C hδ
    (L := A) Q.slice.ker.subtypeL Subtype.val_injective N hN Q.phase Q.phase_shift
    (fun v hv ↦ hNctrl hv) hInj K S hK hS hOff hLiteral ?_
  refine { R with rep_spec := ?_ }
  intro k hk
  obtain ⟨hWindow,hZ,v,hv,hvMap,hq⟩ := R.rep_spec k hk
  have hPhase : Q.phase 0 v.val.map = 0 :=
    (congrArg (Q.phase 0) hvMap).symm.trans
      ((Q.reads_slice _ hWindow).trans (R.rep k).property)
  exact ⟨Q.window_region hWindow,hZ,v,hv,hvMap,hPhase,hq⟩

/-- At every regular moving centre from the original proper-stage
section, the native quotient has a genuine observed chart. Its model is
the exact normalized phase-restricted derivative kernel. -/
theorem exists_observedNativeQuotient
    {axes : D → Vec3} {εL : ℝ} {F : TrineAmbient.TrineKleinHilbertHeightFamily εL}
    {aL : HilbertParameters} (P : OrdinaryStageFamily G φ axes F aL)
    {δ : ℝ} (hw : StageWeight G φ P δ) {stage : Finset E} (hs : stage ≠ ∅)
    {i o : mixedStageChord G (P.data stage) stage} (u : Strip (P.data stage) i o)
    (hn : u.Nonstationary)
    (hOn : Surjective (selectedSection G φ P hw hs u).linearization) :
    let C := selectedSection G φ P hw hs u
    ∃ (Q : ActualPhase C (selectedOrbit G φ P hw hs u)),
      Nonempty (ObservedNativeQuotientAt (X := Q.slice.ker) G φ C
        (stripPoint (P.data stage) i o ⟨u,hn⟩) (C.linearization.comp Q.slice.ker.subtypeL)) := by
  let C := selectedSection G φ P hw hs u
  obtain ⟨Q,K,S,hK,hS,hOff,hLiteral⟩ :=
    exists_actualPhase_with_literalKernel G φ P hw hs u hn
  exact ⟨Q,exists_observedNativeQuotient_of_completedPhysicalSection G φ C hn hw.1.le
    (selectedSection_fredholm G φ P hw hs u).1 hOn
    (selectedOrbit_linearization G φ P hw hs u) Q
    (exists_nativeSelectedStage_actualWeightedInverse G φ P hw hs u)
    (fun b hb hz ↦ exists_nativeStrip_of_selectedZero G φ P hw hs u b (Q.window_region hb) hz)
    K S hK hS hOff hLiteral⟩

end JainFirst.Pairwise.NativeSelectedStageSmooth

/-- info: 'JainFirst.Pairwise.NativeSelectedStageSmooth.exists_observedNativeQuotient' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSelectedStageSmooth.exists_observedNativeQuotient


/-- info: 'JainFirst.Pairwise.NativeSelectedStageSmooth.exists_observedNativeQuotient_of_completedPhysicalSection' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSelectedStageSmooth.exists_observedNativeQuotient_of_completedPhysicalSection
