module

public import JainFirst.Unconditional.ContinuationJets.CorrectionDecay
public import JainFirst.Unconditional.ContinuationJets.CentralRecovery

/-!
# Physical jets of the original coherent correction states

The original producer supplies the state function, its unchanged threshold,
regional membership and exponential norm estimate. The three recovery
predecessors supply smoothness and traces, the physical equation, and finite
energy of that literal map. These conclusions construct the native recovery
without changing its map. The original correction estimate then supplies the
value convergence used by the geometric jet-upgrade theorems.

The geometric upgrades below are explicitly intermediate interfaces. The
paper application discharges them from the original fixed and moving brane
geometry. They are not additional premises of the original paper action.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationJets

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue
  JainFirst.Unconditional.ContinuationSmoothRecovery

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ

variable {X H M : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Every within-chart derivative converges along the whole sequence on
each compact closed-strip set whose limit lies in the chart domain. -/
def PhysicalJetConvergence (g : ℕ → Point → M) (v : Point → M) : Prop :=
  ∀ p (A : Set Point), IsCompact A →
    A ⊆ closedStrip ∩ v ⁻¹' (extChartAt I p).source → ∀ k,
    TendstoUniformlyOn
      (fun n ↦ iteratedFDerivWithin ℝ k (extChartAt I p ∘ g n) closedStrip)
      (iteratedFDerivWithin ℝ k (extChartAt I p ∘ v) closedStrip) atTop A

variable {form : SmoothTwoForm I M} (K : ContinuationData form)
  (lower upper : ChordInterval → Set M)

/-- The central geometric bootstrap, proved separately for the original
compact and moving labels. It contains no gluing or correction data. -/
def CentralJetUpgrade : Prop :=
  ∀ {input output : C(ChordInterval, M)}
    (g : ℕ → ContinuationStrip K lower upper input output) {v : Point → M},
    ContinuousOn v closedStrip →
    TendstoLocallyUniformlyOn (fun n ↦ stripMap (g n).map) v atTop closedStrip →
    PhysicalJetConvergence (I := I) (fun n ↦ stripMap (g n).map) v

/-- The negative endpoint bootstrap, at the exact original shift. -/
def NegativeJetUpgrade : Prop :=
  ∀ {input output : C(ChordInterval, M)}
    (g : ℕ → ContinuationStrip K lower upper input output)
    (length : ℕ → ℝ), Tendsto length atTop atTop →
    ∀ {v : Point → M}, ContinuousOn v closedStrip →
    TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (g n).map (z - (length n, (0 : ℝ)))) v atTop closedStrip →
    PhysicalJetConvergence (I := I)
      (fun n z ↦ stripMap (g n).map (z - (length n, (0 : ℝ)))) v

/-- The positive endpoint bootstrap, at the exact original shift. -/
def PositiveJetUpgrade : Prop :=
  ∀ {input output : C(ChordInterval, M)}
    (g : ℕ → ContinuationStrip K lower upper input output)
    (length : ℕ → ℝ), Tendsto length atTop atTop →
    ∀ {v : Point → M}, ContinuousOn v closedStrip →
    TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap (g n).map (z + (length n, (0 : ℝ)))) v atTop closedStrip →
    PhysicalJetConvergence (I := I)
      (fun n z ↦ stripMap (g n).map (z + (length n, (0 : ℝ)))) v

variable [FiniteDimensional ℝ X] [ProperSpace X]
  {Amb F V : Type}
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {P : StripData form} {L₀ L₁ : Set M}
  {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}

/-- Original negative coherent states, with exactly the three predecessor
properties on their literal maps. The native strips in the conclusion are
constructed from those properties; they are not supplied as a premise. -/
def NegativeFamilyPhysicalJets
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
      (continuationDensity K ((T.frames R (hN.trans hR)).tube.map (state R hR))) openStrip)
    (length : ℕ → ℝ), Tendsto length atTop atTop →
    ∀ (hNeck : ∀ n, N ≤ length n),
    let g := fun n ↦ nativeRecovery (recovery (length n) (hNeck n))
      (equation (length n) (hNeck n)) (energy (length n) (hNeck n))
    PhysicalJetConvergence (I := I) (fun n ↦ stripMap (g n).map) (stripMap w.map) ∧
    PhysicalJetConvergence (I := I)
      (fun n z ↦ stripMap (g n).map (z - (length n, (0 : ℝ)))) (stripMap u.map)

/-- The original positive coherent states and their unchanged native
recoveries, with untranslated centre and positive endpoint translation. -/
def PositiveFamilyPhysicalJets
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
      (continuationDensity K ((T.frames R (hN.trans hR)).tube.map (state R hR))) openStrip)
    (length : ℕ → ℝ), Tendsto length atTop atTop →
    ∀ (hNeck : ∀ n, N ≤ length n),
    let g := fun n ↦ nativeRecovery (recovery (length n) (hNeck n))
      (equation (length n) (hNeck n)) (energy (length n) (hNeck n))
    PhysicalJetConvergence (I := I) (fun n ↦ stripMap (g n).map) (stripMap w.map) ∧
    PhysicalJetConvergence (I := I)
      (fun n z ↦ stripMap (g n).map (z + (length n, (0 : ℝ)))) (stripMap u.map)

/-- The original exponential correction bound and geometric bootstraps
prove the complete negative-family jet statement. No subsequence is chosen. -/
theorem negativeFamilyPhysicalJets
    {input : C(ChordInterval, M)}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (hi : Isometry incl)
    (hCentral : CentralJetUpgrade K lower upper)
    (hEnd : NegativeJetUpgrade K lower upper) : NegativeFamilyPhysicalJets T := by
  intro N hN rate constant hRate state regional _zero bound recovery equation energy length hLength hNeck
  let g := fun n ↦ nativeRecovery (recovery (length n) (hNeck n))
    (equation (length n) (hNeck n)) (energy (length n) (hNeck n))
  have hValues := negative_coherent_component_values T hδ hi N hN hRate
    state regional bound length hLength hNeck
  exact ⟨hCentral g w.smooth.continuousOn hValues.1,
    hEnd g length hLength u.smooth.continuousOn hValues.2⟩

/-- The same argument for the original positive family, retaining the
positive endpoint shift rather than changing the component's phase. -/
theorem positiveFamilyPhysicalJets
    {output : C(ChordInterval, M)}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (hi : Isometry incl)
    (hCentral : CentralJetUpgrade K lower upper)
    (hEnd : PositiveJetUpgrade K lower upper) : PositiveFamilyPhysicalJets T := by
  intro N hN rate constant hRate state regional _zero bound recovery equation energy length hLength hNeck
  let g := fun n ↦ nativeRecovery (recovery (length n) (hNeck n))
    (equation (length n) (hNeck n)) (energy (length n) (hNeck n))
  have hValues := positive_coherent_component_values T hδ hi N hN hRate
    state regional bound length hLength hNeck
  exact ⟨hCentral g w.smooth.continuousOn hValues.1,
    hEnd g length hLength u.smooth.continuousOn hValues.2⟩

end JainFirst.Unconditional.ContinuationJets
