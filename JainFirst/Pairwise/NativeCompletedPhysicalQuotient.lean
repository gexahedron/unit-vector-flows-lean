module

public import JainFirst.Pairwise.NativeSelectedStageObservedOverlap
public import JainFirst.Pairwise.NativeSelectedStageZeroEnergy
import all JainFirst.Pairwise.NativeSelectedStageActualShiftDerivative
import all JainFirst.Pairwise.NativeSelectedStageActualShiftLift
import all JainFirst.Floer.StripCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Unconditional.SelectedSection.Interfaces

/-! Any regular exact retained height section, including an empty-stage
section, produces the same observed native quotient chart as the
nonempty-stage consumer. Its original weight and end paths are retained. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Matrix.Norms.Operator

namespace JainFirst.Pairwise.NativeSelectedStageSmooth

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
open JainFirst.Unconditional.SelectedSection JainFirst.Unconditional.StageRegularity
open JainFirst.Unconditional.OrdinaryStage JainFirst.Unconditional.SelectedWeight
open JainFirst.Unconditional.SelectedTranslation JainFirst.Pairwise.NativeSelectedStageShift
open JainFirst.Unconditional.SelectedEndJets JainFirst.Pairwise.SelectedStageZero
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

local instance completedNativeQuotientExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance completedNativeQuotientManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- The complete regional zero of a retained height section is the
original same-ended native strip, including its finite energy. -/
theorem exists_nativeStrip_of_completedPhysicalZero
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (hδ : 0 < δ)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (b : StripW1p δ C.planes 4) (hb : b ∈ C.chart.region) (hz : C.chart.sectionMap b = 0) :
    ∃ v : Strip A i o, v.map = C.chart.map b := by
  obtain ⟨hSmooth,hEquation,hLower,hUpper,hEnds⟩ :=
    completedPhysicalSection_zero_recovery G φ u C hH b hb hz
  exact ⟨{
    map := C.chart.map b
    atOutput := fun t ↦ (hEnds t).1
    atInput := fun t ↦ (hEnds t).2
    atLower := hLower
    atUpper := hUpper
    smooth := hSmooth
    equation := hEquation
    finiteEnergy := completedPhysicalSection_zero_finiteEnergy G φ u C hδ hH b hb hz },rfl⟩

/-- An original retained regular section with the original height
Hamiltonian and end jets above the retained weight has an observed
native quotient chart, also at the empty stage. The weighted inverse,
regional native recovery, and differentiable shift lift are constructed,
not assumed to be available for that stage. -/
theorem exists_completedPhysicalSection_observedQuotient_of_ambientEndJets
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ rate : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (hδ : 0 < δ) (hRate : δ < rate)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hEnds : AmbientEndJets G A stage i o rate)
    (hn : u.Nonstationary) (hFred : C.linearization.IsFredholm)
    (hOn : Surjective C.linearization) :
    ∃ (orbit : StripW1p δ C.planes 4) (Q : ActualPhase C orbit),
      Nonempty (ObservedNativeQuotientAt (X := Q.slice.ker) G φ C
        (stripPoint A i o ⟨u,hn⟩) (C.linearization.comp Q.slice.ker.subtypeL)) := by
  have hInv : HasActualWeightedInverse G φ C :=
    exists_completedPhysicalSection_actualWeightedInverse G φ u hδ.le hRate C hFred hEnds
  have hInvForLift := hInv
  obtain ⟨O,hO,hCentre,read,hRead,hRead0,hReadSpec⟩ := hInvForLift
  let m (b : ℝ) : Maps := compactStripShift b u.map
  let Actual (p : Maps) : Prop := ∃ v : Strip A i o, v.map = p
  have hActual (b : ℝ) : Actual (m b) := ⟨u.longitudinalShift b,u.longitudinalShift_map b⟩
  let Spec (b : ℝ) (x : StripW1p δ C.planes 4) : Prop :=
    x ∈ C.chart.region ∧ C.chart.map x = m b ∧ C.chart.sectionMap x = 0
  have hSpec (b : ℝ) (hb : m b ∈ O) : Spec b (read ⟨m b,hb,hActual b⟩) := by
    have h := hReadSpec ⟨m b,hb,hActual b⟩
    exact ⟨h.1,h.2.1,h.2.2.1⟩
  obtain ⟨f,hf0,_,r,hr,_,hfSpec⟩ :=
    lift_continuous_actual_curve (X := StripW1p δ C.planes 4) O hO u.map hCentre
      m (continuous_nativeShiftMaps G u) (compactStripShift_zero u.map)
      Actual hActual read hRead hRead0 Spec hSpec
  have hLift : ∀ᶠ b in 𝓝 (0 : ℝ), Spec b (f b) := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr] with b hb
    exact hfSpec b (by simpa only [Metric.mem_ball, Real.dist_eq, sub_zero] using hb)
  obtain ⟨jet,hJetDer,hJetRaw⟩ := retained_shift_hasDerivAt G φ u C hδ.le hRate
    (hEnds u) f hf0 (hLift.mono fun _ h ↦ ⟨h.1,h.2.1⟩)
  obtain ⟨orbit,_,hRaw,hN,_,hOrbit⟩ := C.translationOrbit hH hn hRate (hEnds u)
  have he : jet = orbit := stripW1p_eq_of_ae_eq hJetRaw hRaw
  obtain ⟨Q,K,S,hK,hS,hOff,hLiteral⟩ :=
    exists_completedPhysicalSection_phase_with_literalKernel G φ C hδ.le orbit hN
      f hf0 (he ▸ hJetDer) (hLift.mono fun _ h ↦ h.2.1)
  exact ⟨orbit,Q,exists_observedNativeQuotient_of_completedPhysicalSection G φ C hn
    hδ.le hFred hOn hOrbit Q hInv
    (fun b hb hz ↦ exists_nativeStrip_of_completedPhysicalZero G φ C hδ hH b
      (Q.window_region hb) hz) K S hK hS hOff hLiteral⟩

end JainFirst.Pairwise.NativeSelectedStageSmooth

/-- info: 'JainFirst.Pairwise.NativeSelectedStageSmooth.exists_nativeStrip_of_completedPhysicalZero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSelectedStageSmooth.exists_nativeStrip_of_completedPhysicalZero

/-- info: 'JainFirst.Pairwise.NativeSelectedStageSmooth.exists_completedPhysicalSection_observedQuotient_of_ambientEndJets' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSelectedStageSmooth.exists_completedPhysicalSection_observedQuotient_of_ambientEndJets
