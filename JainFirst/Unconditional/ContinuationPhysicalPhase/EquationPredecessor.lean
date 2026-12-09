module

public import JainFirst.Unconditional.ContinuationPhysicalPhase.PaperPhaseContract
public import JainFirst.Unconditional.ContinuationEquationContinuity.Retained

/-!
# Actual equation-continuity predecessor to the complete paper phase contract

Integration source pinned to continuation-equation PR134 commit
36b150cad95f67da2dd14a0b91942531d300764c. This file is staged on the
phase helper branch and is pending compilation against that actual
dependency. It is not part of the ordinary phase roots before that
dependency is integrated.

The adapter projects existing native C1 witnesses to native C0 with
the same gauge, radius, neighborhood and region clause. It transfers
the existing whole-fibre readout laws and then applies the complete
phase construction to the same explicitly retained original family.
No frame, gauge, weight or endpoint family is reselected.
-/

@[expose] public noncomputable section

open Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPhysicalPhase

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.Pairwise JainFirst.NativeInterface.V2
open JainFirst.Unconditional.ContinuationBreakingFrames
open JainFirst.Unconditional.ContinuationEquationContinuity
open JainFirst.Pairwise.TrineAmbient.GluingProjectionGauge
open JainFirst.Pairwise.NativeCylindricalSelectedComparison

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 6200000
set_option synthInstance.maxHeartbeats 240000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

section NativeProjection

variable {Q E H M Amb F : Type} [TopologicalSpace Q]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F} {centre : Q → C(Square, M)}

/-- Project the actual native C1 witness while keeping its exact
source gauge, positive radius, neighborhood and native-map clauses. -/
theorem hasLocalGaugeNativeC1_to_nativeC0
    (W : ∀ q : Q,
      FramedSectionAt K δ lower upper lowerBrane upperBrane input output A (centre q))
    {a : Q}
    (G : ContinuousWeightedSourceGaugeFamily (fun q ↦ (W q).planes) a)
    (hδ : 0 ≤ δ) (h : HasLocalGaugeNativeC1 W G hδ) :
    HasLocalGaugeNativeC0 (fun q ↦ (W q).tube) G hδ := by
  obtain ⟨ρ, hρ, N, hN, hbase, hregion, _hSmooth, _hC1, hnative⟩ := h
  refine ⟨ρ, hρ, N, hN, hbase, hregion, ?_⟩
  simpa only [ContinuationEquationContinuity.gaugeNativeMap] using hnative

end NativeProjection

section Compact

variable {D : Type} [Fintype D]
attribute [local instance] compactFramesJetProper

variable {form : SmoothTwoForm (sphereProductModel D) (D → UnitSphere)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (D → UnitSphere)}
  {lowerBrane upperBrane : ChordInterval → BraneData (sphereProductModel D) (D → UnitSphere)}
  {δ : ℝ} {Pm Pp : StripData form}
  {L₀m L₁m L₀p L₁p : Set (D → UnitSphere)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- The actual retained compact continuity predicate supplies
the phase predecessor for the same retained value. Its native gauge
is kept before the C1-to-C0 projection at the original weight. -/
theorem retainedCompactIsContinuous_phasePredecessor
    (T : RetainedCompactBreakingFrames K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp)
    (hδ : 0 ≤ δ) (h : RetainedCompactIsContinuous T) :
    RetainedCompactPhasePredecessor T hδ := by
  constructor
  · intro input x y w u
    let S := T.negative input x y w u
    obtain ⟨hNatural, hGauge⟩ := h.1 input x y w u
    obtain ⟨base, hbase, hread⟩ := hNatural
    refine ⟨clockIndependentDisplacementReadout_of_base base hbase hread, ?_⟩
    intro a
    obtain ⟨G, hG⟩ := hGauge a
    exact ⟨G, hasLocalGaugeNativeC1_to_nativeC0
      (fun R : Ici S.start ↦ S.frames R R.property) G hδ (hG hδ)⟩
  · intro output x y w u
    let S := T.positive output x y w u
    obtain ⟨hNatural, hGauge⟩ := h.2 output x y w u
    obtain ⟨base, hbase, hread⟩ := hNatural
    refine ⟨clockIndependentDisplacementReadout_of_base base hbase hread, ?_⟩
    intro a
    obtain ⟨G, hG⟩ := hGauge a
    exact ⟨G, hasLocalGaugeNativeC1_to_nativeC0
      (fun R : Ici S.start ↦ S.frames R R.property) G hδ (hG hδ)⟩

end Compact

section Moving

variable {D : Type} [Fintype D]
local notation "Target" => CobordismFixedBoundaryAmbient (D → UnitSphere)
local notation "IM" => (ModelWithCorners.prod
  (ModelWithCorners.prod 𝓘(ℝ, ℂ) (ModelWithCorners.prod (𝓡 2) (𝓡 2)))
    (sphereProductModel D))
attribute [local instance] movingFramesFeatureBaseNormedGroup
  movingFramesFeatureBaseNormedSpace movingFramesFeatureNormedSpace
  movingFramesFeatureDerivativeNormedSpace movingFramesJetNormedSpace movingFramesJetProper
  movingFramesTraceAtlas movingFramesTraceManifold
variable {rW : ℝ} {hrW : 0 < rW} {W : NativeCylindricalTestWindow hrW}
  {forward : Bool}

variable {form : SmoothTwoForm (IM) (Target)}
  {K : ContinuationData form} {lower upper : ChordInterval → Set (Target)}
  {lowerBrane upperBrane : ChordInterval → BraneData (IM) (Target)}
  {δ : ℝ} {Pm Pp : StripData form}
  {L₀m L₁m L₀p L₁p : Set (Target)}
  {Wm Wp : Type} [NormedAddCommGroup Wm] [NormedSpace ℝ Wm]
  [NormedAddCommGroup Wp] [NormedSpace ℝ Wp]
  {Cm : ∀ x : HamiltonianChord Pm L₀m L₁m, ChordFlowCoordinates Pm L₀m L₁m x.val Wm}
  {Cp : ∀ x : HamiltonianChord Pp L₀p L₁p, ChordFlowCoordinates Pp L₀p L₁p x.val Wp}

/-- The actual retained moving continuity predicate supplies
the phase predecessor for the same retained value. Its native gauge
is kept before the C1-to-C0 projection at the original weight. -/
theorem retainedMovingIsContinuous_phasePredecessor
    (T : RetainedMovingBreakingFrames W forward K lower upper lowerBrane upperBrane δ Pm Pp
      L₀m L₁m L₀p L₁p Cm Cp)
    (hδ : 0 ≤ δ) (h : RetainedMovingIsContinuous T) :
    RetainedMovingPhasePredecessor T hδ := by
  constructor
  · intro input x y w u
    let S := T.negative input x y w u
    obtain ⟨hNatural, hGauge⟩ := h.1 input x y w u
    refine ⟨hNatural, ?_⟩
    intro a
    obtain ⟨G, hG⟩ := hGauge a
    exact ⟨G, hasLocalGaugeNativeC1_to_nativeC0
      (fun R : Ici S.start ↦ S.frames R R.property) G hδ (hG hδ)⟩
  · intro output x y w u
    let S := T.positive output x y w u
    obtain ⟨hNatural, hGauge⟩ := h.2 output x y w u
    refine ⟨hNatural, ?_⟩
    intro a
    obtain ⟨G, hG⟩ := hGauge a
    exact ⟨G, hasLocalGaugeNativeC1_to_nativeC0
      (fun R : Ici S.start ↦ S.frames R R.property) G hδ (hG hδ)⟩

end Moving

end JainFirst.Unconditional.ContinuationPhysicalPhase
