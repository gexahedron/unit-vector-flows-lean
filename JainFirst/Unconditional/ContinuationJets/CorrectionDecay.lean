module

public import JainFirst.Unconditional.ContinuationJets.ComponentValues

/-!
# Use the original coherent correction decay clause

The original producer supplies one rate, constant, threshold, and state
function. These results consume that clause directly and do not select a
different state or require physical convergence as an extra hypothesis.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationJets

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationBreakingFrames
  JainFirst.Unconditional.ContinuationBreakingPreglue

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

/-- Exponential decay in the original varying source norms implies their
vanishing along every supplied cofinal sequence. No subsequence is taken. -/
theorem tendsto_norm_of_exponential_bound
    {S : ℕ → Type*} [∀ n, NormedAddCommGroup (S n)]
    {rate constant : ℝ} (hRate : 0 < rate)
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
    (state : ∀ n, S n)
    (bound : ∀ n, ‖state n‖ ≤ constant * Real.exp (-(rate * length n))) :
    Tendsto (fun n ↦ ‖state n‖) atTop (𝓝 0) := by
  have hExp : Tendsto (fun R : ℝ ↦ Real.exp (-(rate * R))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hRate)
  have hBound : Tendsto (fun R : ℝ ↦ constant * Real.exp (-(rate * R)))
      atTop (𝓝 0) := by
    simpa only [mul_zero] using hExp.const_mul constant
  exact squeeze_zero (fun _ ↦ norm_nonneg _) bound (hBound.comp hLength)

variable {X H M Amb F V : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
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

/-- Apply the value convergence theorem directly to the state function
and exponential norm bound of the original negative coherent family. -/
theorem negative_coherent_component_values
    {input : C(ChordInterval, M)}
    {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}
    (T : NegativeBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (hi : Isometry incl)
    (N : ℝ) (hN : T.start ≤ N) {rate constant : ℝ} (hRate : 0 < rate)
    (state : ∀ (R : ℝ) (hR : N ≤ R), StripW1p δ (T.frames R (hN.trans hR)).planes 4)
    (regional : ∀ R hR, state R hR ∈ (T.frames R (hN.trans hR)).tube.region)
    (bound : ∀ R hR, ‖state R hR‖ ≤ constant * Real.exp (-(rate * R)))
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
    (hNeck : ∀ n, N ≤ length n) :
    TendstoLocallyUniformlyOn
      (fun n ↦ stripMap ((T.frames (length n) (hN.trans (hNeck n))).tube.map
        (state (length n) (hNeck n))))
      (stripMap w.map) atTop Floer.closedStrip ∧
    TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap ((T.frames (length n) (hN.trans (hNeck n))).tube.map
        (state (length n) (hNeck n))) (z - (length n, 0)))
      (stripMap u.map) atTop Floer.closedStrip := by
  apply negative_component_values T hδ hi length hLength
    (fun n ↦ hN.trans (hNeck n)) (fun n ↦ state (length n) (hNeck n))
    (fun n ↦ regional (length n) (hNeck n))
  exact tendsto_norm_of_exponential_bound hRate length hLength
    (fun n ↦ state (length n) (hNeck n)) (fun n ↦ bound (length n) (hNeck n))

/-- Apply the value convergence theorem directly to the state function
and exponential norm bound of the original positive coherent family. -/
theorem positive_coherent_component_values
    {output : C(ChordInterval, M)}
    {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}
    (T : PositiveBreakingFrames incl F lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (hi : Isometry incl)
    (N : ℝ) (hN : T.start ≤ N) {rate constant : ℝ} (hRate : 0 < rate)
    (state : ∀ (R : ℝ) (hR : N ≤ R), StripW1p δ (T.frames R (hN.trans hR)).planes 4)
    (regional : ∀ R hR, state R hR ∈ (T.frames R (hN.trans hR)).tube.region)
    (bound : ∀ R hR, ‖state R hR‖ ≤ constant * Real.exp (-(rate * R)))
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
    (hNeck : ∀ n, N ≤ length n) :
    TendstoLocallyUniformlyOn
      (fun n ↦ stripMap ((T.frames (length n) (hN.trans (hNeck n))).tube.map
        (state (length n) (hNeck n))))
      (stripMap w.map) atTop Floer.closedStrip ∧
    TendstoLocallyUniformlyOn
      (fun n z ↦ stripMap ((T.frames (length n) (hN.trans (hNeck n))).tube.map
        (state (length n) (hNeck n))) (z + (length n, 0)))
      (stripMap u.map) atTop Floer.closedStrip := by
  apply positive_component_values T hδ hi length hLength
    (fun n ↦ hN.trans (hNeck n)) (fun n ↦ state (length n) (hNeck n))
    (fun n ↦ regional (length n) (hNeck n))
  exact tendsto_norm_of_exponential_bound hRate length hLength
    (fun n ↦ state (length n) (hNeck n)) (fun n ↦ bound (length n) (hNeck n))

end JainFirst.Unconditional.ContinuationJets
