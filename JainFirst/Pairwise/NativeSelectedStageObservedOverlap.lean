module

public import JainFirst.Pairwise.NativeSelectedStageTransitionData
public import JainFirst.Analysis.SmoothQuotientOverlapPhase
import all JainFirst.Floer.StripTopologyCore
import all JainFirst.Unconditional.SelectedSection.Interfaces

/-! On an overlap, the actual physical phase and finite moments express
the transition map without differentiating ambient weighted translations. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedStageSmooth

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedTranslation JainFirst.Pairwise.NativeSelectedStageShift
open JainFirst.Pairwise.NativeSelectedStageQuotient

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

local instance observedOverlapExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance observedOverlapManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Every overlap between observed charts of the same original native
quotient is smooth in their original finite-dimensional coordinates. -/
theorem contDiffOn_observedNativeQuotient_transition
    {axes axes' : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u u' : Strip A i o} {δ δ' : ℝ}
    {C : CompletedPhysicalSection G φ axes u δ} {C' : CompletedPhysicalSection G φ axes' u' δ'}
    {q q' : Floer.StripModuli i o}
    (S : ObservedNativeQuotient (X := X) C q) (T : ObservedNativeQuotient (X := Y) C' q') :
    ContDiffOn ℝ ∞ (fun x ↦ T.chart (S.chart.symm x)) (S.chart.symm.trans T.chart).source := by
  intro x₀ hx₀
  let xToMod (x : X) := S.chart.symm x
  let transition (x : X) := T.chart (xToMod x)
  let O := (S.chart.symm.trans T.chart).source
  have hO : IsOpen O := (S.chart.symm.trans T.chart).open_source
  have hxS : x₀ ∈ S.chart.target := hx₀.1
  have hxT : xToMod x₀ ∈ T.chart.source := hx₀.2
  obtain ⟨hbS,_,s,hsN,hsMap,_,hsQuot,_⟩ := S.representative x₀ hxS
  obtain ⟨_,_,t,htN,_,htPhase,htQuot,_⟩ :=
    T.representative (transition x₀) (T.chart.map_source hxT)
  have heq : stripPoint A i o t = stripPoint A i o s :=
    htQuot.symm.trans ((T.chart.left_inv hxT).trans hsQuot)
  obtain ⟨a₀,ha₀⟩ := Quotient.exact heq
  have ha : t.val.map = compactStripShift a₀ s.val.map :=
    Floer.compactStripMap_ext fun r η ↦
      (ha₀ r η).trans (Floer.compactStripShift_finite a₀ s.val.map r η).symm
  let f (x : X) := C.chart.map (S.rep x)
  let shifted (p : X × ℝ) := compactStripShift p.2 (f p.1)
  let phase (p : X × ℝ) := T.phase p.2 (f p.1)
  let read (p : X × ℝ) := T.observation (shifted p)
  let source (p : X × ℝ) := (p.2,S.rep p.1)
  have hRepRegion (x : X) (hx : x ∈ S.chart.target) : S.rep x ∈ C.chart.region :=
    (S.representative x hx).1
  have hSrcSmooth : ContDiffOn ℝ ∞ source (S.chart.target ×ˢ (univ : Set ℝ)) :=
    contDiff_snd.contDiffOn.prodMk
      (S.rep_smooth.comp contDiff_fst.contDiffOn (fun _ hp ↦ hp.1))
  have hSrcRegion : MapsTo source (S.chart.target ×ˢ (univ : Set ℝ)) (univ ×ˢ C.chart.region) :=
    fun p hp ↦ ⟨mem_univ _,hRepRegion p.1 hp.1⟩
  have hOpen : IsOpen (S.chart.target ×ˢ (univ : Set ℝ)) :=
    S.chart.open_target.prod isOpen_univ
  have hAt : (x₀,a₀) ∈ S.chart.target ×ˢ (univ : Set ℝ) := ⟨hxS,mem_univ _⟩
  have hRead : ContDiffAt ℝ ∞ read (x₀,a₀) :=
    ((T.shifted_observation_smooth C).comp hSrcSmooth hSrcRegion).contDiffAt (hOpen.mem_nhds hAt)
  have hInt := contDiffOn_crossSectionPhysicalMoment G φ C T.kernel T.kernel_smooth
    T.kernelSupport T.kernelSupport_compact T.kernel_zero_off
  have hPhase : ContDiffAt ℝ ∞ phase (x₀,a₀) := by
    apply ((hInt.comp hSrcSmooth hSrcRegion).contDiffAt (hOpen.mem_nhds hAt)).congr_of_eventuallyEq
    exact Eventually.of_forall fun p ↦ (T.phase_literal p.2 (f p.1)).trans
      (stripShiftIntegral_compactStripShift ι T.kernel (f p.1) p.2)
  have hShift₀ : shifted (x₀,a₀) = t.val.map := by
    change compactStripShift a₀ (C.chart.map (S.rep x₀)) = _
    rw [hsMap,← ha]
  have hZero : phase (x₀,a₀) = 0 := by
    change T.phase a₀ (f x₀) = 0
    rw [T.phase_shift]
    change T.phase 0 (shifted (x₀,a₀)) = 0
    rwa [hShift₀]
  let slope := deriv (fun a ↦ T.phase a t.val.map) 0
  have hslope : 0 < slope := T.phase_deriv_pos t htN
  have hDiffT : DifferentiableAt ℝ (fun a ↦ T.phase a t.val.map) 0 :=
    differentiableAt_of_deriv_ne_zero hslope.ne'
  have hDh : HasDerivAt (fun a ↦ phase (x₀,a)) slope a₀ := by
    have hDt : HasDerivAt (fun a ↦ T.phase a t.val.map) slope (a₀-a₀) := by
      simpa only [sub_self] using hDiffT.hasDerivAt
    have hDa : HasDerivAt (fun a : ℝ ↦ a-a₀) 1 a₀ := (hasDerivAt_id a₀).sub_const a₀
    have h := hDt.comp (h := fun a : ℝ ↦ a-a₀) a₀ hDa
    rw [mul_one] at h
    apply h.congr_of_eventuallyEq
    apply Eventually.of_forall
    intro a
    change T.phase a (f x₀) = T.phase (a-a₀) t.val.map
    rw [T.phase_shift a, T.phase_shift (a-a₀),show f x₀ = s.val.map from hsMap,
      ha,← compactStripShift_add,sub_add_cancel]
  let N := {v : Strip A i o // v.Nonstationary}
  have hInd : IsInducing (fun v : N ↦ v.val.map) :=
    (show IsInducing (fun v : Strip A i o ↦ v.map) from ⟨rfl⟩).comp
      IsEmbedding.subtypeVal.isInducing
  obtain ⟨V,hV,hVN⟩ := hInd.isOpen_iff.mp T.nativeWindow_open
  have htV : t.val.map ∈ V := show t ∈ (fun v : N ↦ v.val.map) ⁻¹' V from hVN ▸ htN
  have hPhysical : ContinuousAt f x₀ :=
    (C.tube.continuousOn_map.comp S.rep_smooth.continuousOn hRepRegion).continuousAt
      (S.chart.open_target.mem_nhds hxS)
  have hShiftCont : ContinuousAt shifted (x₀,a₀) := by
    have hPair : ContinuousAt (fun p : X × ℝ ↦ (p.2,f p.1)) (x₀,a₀) :=
      continuous_snd.continuousAt.prodMk ((show ContinuousAt f (x₀,a₀).1 from hPhysical).comp
        (continuous_fst (X := X) (Y := ℝ)).continuousAt)
    exact continuous_compactStripShift.continuousAt.comp hPair
  have hNear : ∀ᶠ p in 𝓝 (x₀,a₀), shifted p ∈ V :=
    hShiftCont.tendsto.eventually (hV.mem_nhds (hShift₀.symm ▸ htV))
  have hOverlap : ∀ᶠ p in 𝓝 (x₀,a₀), p.1 ∈ O :=
    continuous_fst.continuousAt.tendsto.eventually (hO.mem_nhds hx₀)
  have hMatch : ∀ᶠ p in 𝓝 (x₀,a₀), phase p = 0 → transition p.1 = read p := by
    filter_upwards [hNear,hOverlap] with p hp hOverlap'
    intro hpZero
    obtain ⟨_,_,v,_,hvMap,_,hvQuot,_⟩ := S.representative p.1 hOverlap'.1
    obtain ⟨_,_,w,hwN,_,hwPhase,hwQuot,hwObs⟩ :=
      T.representative (transition p.1) (T.chart.map_source hOverlap'.2)
    let moved := shiftNativeStrip A i o p.2 v
    have hmMap : moved.val.map = shifted p := by
      change moved.val.map = compactStripShift p.2 (C.chart.map (S.rep p.1))
      rw [shiftNativeStrip_map,hvMap]
    have hmN : moved ∈ T.nativeWindow := by
      rw [← hVN]
      change moved.val.map ∈ V
      exact hmMap.symm ▸ hp
    have hmPhase : T.phase 0 moved.val.map = 0 := by
      rw [hmMap]
      exact (T.phase_shift p.2 (f p.1)).symm.trans hpZero
    have hmQuot : stripPoint A i o moved = stripPoint A i o w := by
      calc
        _ = stripPoint A i o v := stripPoint_shiftNativeStrip A i o p.2 v
        _ = xToMod p.1 := hvQuot.symm
        _ = T.chart.symm (transition p.1) := (T.chart.left_inv hOverlap'.2).symm
        _ = _ := hwQuot
    have hM := T.slice_injective ⟨hmN,hmPhase⟩ ⟨hwN,hwPhase⟩ hmQuot
    exact (hwObs.symm.trans (congrArg (fun z : N ↦ T.observation z.val.map) hM.symm)).trans
      (congrArg T.observation hmMap)
  exact (contDiffAt_of_phaseMatchedObservation hPhase hZero hDh hslope.ne' hRead
    hMatch).contDiffWithinAt

end JainFirst.Pairwise.NativeSelectedStageSmooth

/-- info: 'JainFirst.Pairwise.NativeSelectedStageSmooth.contDiffOn_observedNativeQuotient_transition' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSelectedStageSmooth.contDiffOn_observedNativeQuotient_transition
