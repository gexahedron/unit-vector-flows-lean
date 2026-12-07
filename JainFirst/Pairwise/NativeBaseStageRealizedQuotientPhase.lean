module

public import JainFirst.Pairwise.NativeCompletedPhysicalQuotient
import all JainFirst.Pairwise.NativeSelectedStageActualShiftDerivative
import all JainFirst.Pairwise.NativeSelectedStageActualShiftLift
import all JainFirst.Floer.StripCore
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.Unconditional.SelectedSection.Interfaces

/-! Recover the exact original weighted shift and normalized phase separately from the
finite-dimensional observed chart, so realized base-stage slice charts can consume them. -/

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

local instance realizedSlicePhaseExponent : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local instance realizedSlicePhaseManifold : IsManifold (sphereProductModel D) ∞ Pt := by
  let : IsManifold (𝓡 2) ω UnitSphere := inferInstance
  let h : IsManifold (𝓡 2) ∞ UnitSphere := IsManifold.of_le (n := ω) le_top
  let : ∀ _ : D, IsManifold (𝓡 2) ∞ UnitSphere := fun _ ↦ h
  exact TauCeti.instIsManifoldPi (I := fun _ : D ↦ 𝓡 2) (M := fun _ : D ↦ UnitSphere)

/-- An exact completed section has a physical shift lift, normalized phase,
and weighted readback at the original rate and weight. -/
theorem exists_completedPhysicalSection_realizedSlicePhase
    {axes : D → Vec3} {A : StripData σ} {stage : Finset E}
    {i o : mixedStageChord G A stage} {u : Strip A i o} {δ rate : ℝ}
    (C : CompletedPhysicalSection G φ axes u δ) (hδ : 0 < δ) (hRate : δ < rate)
    (hH : A.hamiltonian = (mixedStageRoundData axes).hamiltonian)
    (hEnds : AmbientEndJets G A stage i o rate)
    (hn : u.Nonstationary) (hFred : C.linearization.IsFredholm) :
    HasActualWeightedInverse G φ C ∧
    ∃ (orbit : StripW1p δ C.planes 4) (_Q : ActualPhase C orbit)
      (f : ℝ → StripW1p δ C.planes 4),
      C.linearization orbit = 0 ∧ f 0 = 0 ∧ HasDerivAt f orbit 0 ∧
      ∀ᶠ b in 𝓝 (0 : ℝ), f b ∈ C.chart.region ∧
        C.chart.map (f b) = compactStripShift b u.map ∧ C.chart.sectionMap (f b) = 0 := by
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
  obtain ⟨Q,_K,_S,_hK,_hS,_hOff,_hLiteral⟩ :=
    exists_completedPhysicalSection_phase_with_literalKernel G φ C hδ.le orbit hN
      f hf0 (he ▸ hJetDer) (hLift.mono fun _ h ↦ h.2.1)
  exact ⟨hInv,orbit,Q,f,hOrbit,hf0,he ▸ hJetDer,hLift⟩

end JainFirst.Pairwise.NativeSelectedStageSmooth

/-- info: 'JainFirst.Pairwise.NativeSelectedStageSmooth.exists_completedPhysicalSection_realizedSlicePhase' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Pairwise.NativeSelectedStageSmooth.exists_completedPhysicalSection_realizedSlicePhase
