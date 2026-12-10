module

public import JainFirst.Unconditional.ContinuationInjectivity.RetainedAlignment
public import JainFirst.Unconditional.ContinuationInjectivity.Injectivity
public import JainFirst.Unconditional.ContinuationInjectivity.SameReference

/-!
# Injectivity of the same original continuation correction family

The reference tube is a member of the supplied original frame family.
Its actual chart, fixed test and normalized covector are exactly the
physical-phase predecessor's data.  The whole-region pullback and the
original correction's slice membership give the zero phase equation.
Uniform exterior control and local phase uniqueness are both derived.

The result applies to any original compact or moving target with its
original isometric inclusion.  It compares literal physical maps and
changes only the lower neck threshold.  No inverse, correction, phase,
frame, radius, weight, brane or endpoint is selected again.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationInjectivity

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 180000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "IP" => 𝓘(ℝ, Point)

variable {X H M Amb F V : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [SigmaCompactSpace M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {P : StripData form} {L₀ L₁ : Set M}
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

/-- Negative breaking: the original physical map determines the neck on
a later ray of the same supplied state family.  All premises below are
the original correction, reference-phase and whole-region slice data;
no injectivity, comparison estimate or unique-phase premise is supplied. -/
theorem negative_retained_neck_injective
    {input : C(ChordInterval, M)}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (hi : Isometry incl) (hu : u.Nonstationary)
    (N : ℝ) (hN : T.start ≤ N) {rate constant : ℝ} (hRate : 0 < rate)
    (state : ∀ (R : ℝ) (hR : N ≤ R), StripW1p δ (T.frames R (hN.trans hR)).planes 4)
    (regional : ∀ R hR, state R hR ∈ (T.frames R (hN.trans hR)).tube.region)
    (bound : ∀ R hR, ‖state R hR‖ ≤ constant * Real.exp (-(rate * R)))
    (referenceNeck : ℝ) (hRef : T.start ≤ referenceNeck)
    (test : InteriorPhaseTest X)
    (chart : PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, X)) (ModelWithCorners.prod IP I)
      (Point × X) (Point × M) ∞)
    (hSource : chart.source = openStrip ×ˢ ball (0 : X) (T.frames referenceNeck hRef).tube.radius)
    (hGraph : (chart : Point × X → Point × M) = augmentedTube (T.frames referenceNeck hRef).tube)
    (hCentre : ∀ z ∈ tsupport test.cutoff,
      (T.frames referenceNeck hRef).tube.tube (z - (referenceNeck, 0), 0) = stripMap u.map z)
    (hNorm : (∫ z, test.cutoff z * test.covector
      ((T.frames referenceNeck hRef).tube.frame 0 (z - (referenceNeck, 0))
        (mfderiv IP I (stripMap u.map) z (1, 0)))) = 1)
    (functional : ∀ (R : ℝ) (hR : N ≤ R),
      StripW1p δ (T.frames R (hN.trans hR)).planes 4 →L[ℝ] ℝ)
    (hPullback : ∀ (R : ℝ) (hR : N ≤ R)
      (b : StripW1p δ (T.frames R (hN.trans hR)).planes 4),
      b ∈ (T.frames R (hN.trans hR)).tube.region →
      physicalPhase test chart referenceNeck (ContinuousLinearEquiv.refl ℝ X)
        (shiftedPhysicalMap R ((T.frames R (hN.trans hR)).tube.map b)) = functional R hR b)
    (hSlice : ∀ R hR, functional R hR (state R hR) = 0) :
    ∃ B : ℝ, ∃ hB : N ≤ B,
      ∀ (R R' : ℝ) (hR : B ≤ R) (hR' : B ≤ R'),
        (T.frames R (hN.trans (hB.trans hR))).tube.map (state R (hB.trans hR)) =
          (T.frames R' (hN.trans (hB.trans hR'))).tube.map (state R' (hB.trans hR')) →
        R = R' := by
  obtain ⟨ε, hε, U, hU, huU, hUnique⟩ := exists_same_reference_phase_unique_small_shift
    u (T.frames referenceNeck hRef).tube test chart referenceNeck hSource hGraph hCentre hNorm
  have hZero : ∀ᶠ R : ℝ in atTop, ∀ hR : N ≤ R,
      physicalPhase test chart referenceNeck (ContinuousLinearEquiv.refl ℝ X)
        (shiftedPhysicalMap R ((T.frames R (hN.trans hR)).tube.map (state R hR))) = 0 :=
    Filter.Eventually.of_forall fun R hR ↦
      (hPullback R hR (state R hR) (regional R hR)).trans (hSlice R hR)
  exact negative_maps_neck_injective_of_phase u hu N
    (fun R hR ↦ (T.frames R (hN.trans hR)).tube.map (state R hR))
    (fun ε hε ↦ eventually_negative_retained_outer_approximation T hδ hi N hN hRate
      state regional bound hε)
    (physicalPhase test chart referenceNeck (ContinuousLinearEquiv.refl ℝ X))
    hZero hε hU huU hUnique

/-- Positive breaking: the same retained conclusion with the original
negative recentering sign.  The reference remains the tube at its own
original neck, and the correction maps are never translated in the
injectivity conclusion. -/
theorem positive_retained_neck_injective
    {output : C(ChordInterval, M)}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (hi : Isometry incl) (hu : u.Nonstationary)
    (N : ℝ) (hN : T.start ≤ N) {rate constant : ℝ} (hRate : 0 < rate)
    (state : ∀ (R : ℝ) (hR : N ≤ R), StripW1p δ (T.frames R (hN.trans hR)).planes 4)
    (regional : ∀ R hR, state R hR ∈ (T.frames R (hN.trans hR)).tube.region)
    (bound : ∀ R hR, ‖state R hR‖ ≤ constant * Real.exp (-(rate * R)))
    (referenceNeck : ℝ) (hRef : T.start ≤ referenceNeck)
    (test : InteriorPhaseTest X)
    (chart : PartialDiffeomorph (ModelWithCorners.prod IP 𝓘(ℝ, X)) (ModelWithCorners.prod IP I)
      (Point × X) (Point × M) ∞)
    (hSource : chart.source = openStrip ×ˢ ball (0 : X) (T.frames referenceNeck hRef).tube.radius)
    (hGraph : (chart : Point × X → Point × M) = augmentedTube (T.frames referenceNeck hRef).tube)
    (hCentre : ∀ z ∈ tsupport test.cutoff,
      (T.frames referenceNeck hRef).tube.tube (z - (-referenceNeck, 0), 0) = stripMap u.map z)
    (hNorm : (∫ z, test.cutoff z * test.covector
      ((T.frames referenceNeck hRef).tube.frame 0 (z - (-referenceNeck, 0))
        (mfderiv IP I (stripMap u.map) z (1, 0)))) = 1)
    (functional : ∀ (R : ℝ) (hR : N ≤ R),
      StripW1p δ (T.frames R (hN.trans hR)).planes 4 →L[ℝ] ℝ)
    (hPullback : ∀ (R : ℝ) (hR : N ≤ R)
      (b : StripW1p δ (T.frames R (hN.trans hR)).planes 4),
      b ∈ (T.frames R (hN.trans hR)).tube.region →
      physicalPhase test chart (-referenceNeck) (ContinuousLinearEquiv.refl ℝ X)
        (shiftedPhysicalMap (-R) ((T.frames R (hN.trans hR)).tube.map b)) = functional R hR b)
    (hSlice : ∀ R hR, functional R hR (state R hR) = 0) :
    ∃ B : ℝ, ∃ hB : N ≤ B,
      ∀ (R R' : ℝ) (hR : B ≤ R) (hR' : B ≤ R'),
        (T.frames R (hN.trans (hB.trans hR))).tube.map (state R (hB.trans hR)) =
          (T.frames R' (hN.trans (hB.trans hR'))).tube.map (state R' (hB.trans hR')) →
        R = R' := by
  obtain ⟨ε, hε, U, hU, huU, hUnique⟩ := exists_same_reference_phase_unique_small_shift
    u (T.frames referenceNeck hRef).tube test chart (-referenceNeck) hSource hGraph hCentre hNorm
  have hZero : ∀ᶠ R : ℝ in atTop, ∀ hR : N ≤ R,
      physicalPhase test chart (-referenceNeck) (ContinuousLinearEquiv.refl ℝ X)
        (shiftedPhysicalMap (-R) ((T.frames R (hN.trans hR)).tube.map (state R hR))) = 0 :=
    Filter.Eventually.of_forall fun R hR ↦
      (hPullback R hR (state R hR) (regional R hR)).trans (hSlice R hR)
  exact positive_maps_neck_injective_of_phase u hu N
    (fun R hR ↦ (T.frames R (hN.trans hR)).tube.map (state R hR))
    (fun ε hε ↦ eventually_positive_retained_outer_approximation T hδ hi N hN hRate
      state regional bound hε)
    (physicalPhase test chart (-referenceNeck) (ContinuousLinearEquiv.refl ℝ X))
    hZero hε hU huU hUnique

end JainFirst.Unconditional.ContinuationInjectivity
