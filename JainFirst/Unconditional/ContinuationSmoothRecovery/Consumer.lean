module

public import JainFirst.Unconditional.ContinuationSmoothRecovery.Paper

/-!
# Apply recovery to the same coherent correction states

The coherent correction producer is a separate open action. These consumers
use exactly its regional-zero clauses (or its original closed-ball clause)
and preserve its supplied state function and neck threshold. Additional
inverse, slice, uniqueness, decay and continuity fields are not needed by
elliptic recovery. No new family or state is chosen here.
-/

@[expose] public noncomputable section

open Filter Function Manifold Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationSmoothRecovery

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {X H M Amb F : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {preglue : ℝ → C(Square, M)}
  (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane
    input output preglue)

/-- Restrict universal regional-zero recovery to the literal state function
of a supplied coherent correction family. The original threshold `N` is
unchanged, and the recovered map is exactly the original tube readout of
`state R hR`, with the original input/output chords and boundary tracks. -/
theorem FamilySmoothRecovery.recover_coherent_states
    (hRecovery : FamilySmoothRecovery T) (N : ℝ) (hN : T.start ≤ N)
    (state : ∀ (R : ℝ) (hR : N ≤ R), StripW1p δ (T.frames R (hN.trans hR)).planes 4)
    (regional : ∀ R hR, state R hR ∈ (T.frames R (hN.trans hR)).tube.region)
    (zero : ∀ R hR, (T.frames R (hN.trans hR)).sectionMap (state R hR) = 0) :
    ∀ R hR, RecoveredMap (I := I) lower upper input output
      ((T.frames R (hN.trans hR)).tube.map (state R hR)) := by
  intro R hR
  exact hRecovery R (hN.trans hR) (state R hR) (regional R hR) (zero R hR)

/-- The original correction clause places each selected zero in a closed
ball contained in its original tube region. This version consumes that
clause directly. No smaller ball, later threshold, new zero or additional
regularity hypothesis is introduced. -/
theorem FamilySmoothRecovery.recover_coherent_states_of_ball
    (hRecovery : FamilySmoothRecovery T) (N : ℝ) (hN : T.start ≤ N) (r : ℝ)
    (state : ∀ (R : ℝ) (hR : N ≤ R), StripW1p δ (T.frames R (hN.trans hR)).planes 4)
    (ball_region : ∀ R hR, closedBall (0 : StripW1p δ (T.frames R (hN.trans hR)).planes 4) r ⊆
      (T.frames R (hN.trans hR)).tube.region)
    (bound : ∀ R hR, ‖state R hR‖ ≤ r)
    (zero : ∀ R hR, (T.frames R (hN.trans hR)).sectionMap (state R hR) = 0) :
    ∀ R hR, RecoveredMap (I := I) lower upper input output
      ((T.frames R (hN.trans hR)).tube.map (state R hR)) := by
  apply FamilySmoothRecovery.recover_coherent_states T hRecovery N hN state _ zero
  intro R hR
  apply ball_region R hR
  simpa only [mem_closedBall, dist_zero_right] using bound R hR

end JainFirst.Unconditional.ContinuationSmoothRecovery
