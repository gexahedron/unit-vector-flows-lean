module

public import JainFirst.Unconditional.ContinuationJets.CoherentFamilies
public import JainFirst.Unconditional.ContinuationEnergyConvergence.NeckLimit

/-!
# Original continuation recovery energy contracts

The definitions retain the original state function and its threshold, full
coordinate region, section equation, correction bound and all three physical
recovery properties. Their conclusions concern the literal native recoveries
on the entire real neck tail. No new state, phase, weight or endpoint is chosen.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationEnergyConvergence

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationJets
  JainFirst.Unconditional.ContinuationSmoothRecovery

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ

variable {X H M : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [FiniteDimensional ℝ X] [ProperSpace X]
  {Amb F V : Type}
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {P : StripData form} {L₀ L₁ : Set M}
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

/-- Full negative-family energy convergence, on every real neck above the
original retained threshold. The native map is built from the same recovery,
physical equation and finite-energy inputs used by the physical-jet action. -/
def NegativeFamilyEnergyConvergence
    {input : C(ChordInterval, M)}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u) : Prop :=
  ∀ (N : ℝ) (hN : T.start ≤ N) (rate constant : ℝ), 0 < rate →
    ∀ (state : ∀ (R : ℝ) (hR : N ≤ R), StripW1p δ (T.frames R (hN.trans hR)).planes 4),
    (∀ R hR, state R hR ∈ (T.frames R (hN.trans hR)).tube.region) →
    (∀ R hR, (T.frames R (hN.trans hR)).sectionMap (state R hR) = 0) →
    (∀ R hR, ‖state R hR‖ ≤ constant * Real.exp (-(rate * R))) →
    ∀ (recovery : ∀ R hR, RecoveredMap (I := I) lower upper input y.val
      ((T.frames R (hN.trans hR)).tube.map (state R hR)))
    (equation : ∀ R hR, ∀ z ∈ openStrip,
      mfderiv 𝓘(ℝ, Point) I
        (stripMap ((T.frames R (hN.trans hR)).tube.map (state R hR))) z (1, 0) +
        K.complexStructure.tangentEndomorphism
          (z, stripMap ((T.frames R (hN.trans hR)).tube.map (state R hR)) z)
          (continuationTimeDerivative K ((T.frames R (hN.trans hR)).tube.map (state R hR)) z) = 0)
    (energy : ∀ R hR, IntegrableOn
      (continuationDensity K ((T.frames R (hN.trans hR)).tube.map (state R hR))) openStrip),
    Tendsto (fun R : Ici N ↦
      (nativeRecovery (recovery R.1 R.2) (equation R.1 R.2) (energy R.1 R.2)).energy)
      (comap (fun R : Ici N ↦ (R : ℝ)) atTop) (𝓝 (w.energy + u.toContinuation.energy))

/-- Full positive-family energy convergence with the original positive
phase and the same complete real neck tail. -/
def PositiveFamilyEnergyConvergence
    {output : C(ChordInterval, M)}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u) : Prop :=
  ∀ (N : ℝ) (hN : T.start ≤ N) (rate constant : ℝ), 0 < rate →
    ∀ (state : ∀ (R : ℝ) (hR : N ≤ R), StripW1p δ (T.frames R (hN.trans hR)).planes 4),
    (∀ R hR, state R hR ∈ (T.frames R (hN.trans hR)).tube.region) →
    (∀ R hR, (T.frames R (hN.trans hR)).sectionMap (state R hR) = 0) →
    (∀ R hR, ‖state R hR‖ ≤ constant * Real.exp (-(rate * R))) →
    ∀ (recovery : ∀ R hR, RecoveredMap (I := I) lower upper y.val output
      ((T.frames R (hN.trans hR)).tube.map (state R hR)))
    (equation : ∀ R hR, ∀ z ∈ openStrip,
      mfderiv 𝓘(ℝ, Point) I
        (stripMap ((T.frames R (hN.trans hR)).tube.map (state R hR))) z (1, 0) +
        K.complexStructure.tangentEndomorphism
          (z, stripMap ((T.frames R (hN.trans hR)).tube.map (state R hR)) z)
          (continuationTimeDerivative K ((T.frames R (hN.trans hR)).tube.map (state R hR)) z) = 0)
    (energy : ∀ R hR, IntegrableOn
      (continuationDensity K ((T.frames R (hN.trans hR)).tube.map (state R hR))) openStrip),
    Tendsto (fun R : Ici N ↦
      (nativeRecovery (recovery R.1 R.2) (equation R.1 R.2) (energy R.1 R.2)).energy)
      (comap (fun R : Ici N ↦ (R : ℝ)) atTop) (𝓝 (w.energy + u.toContinuation.energy))

end JainFirst.Unconditional.ContinuationEnergyConvergence
