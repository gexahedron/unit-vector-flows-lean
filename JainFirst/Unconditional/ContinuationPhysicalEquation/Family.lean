module

public import JainFirst.Unconditional.ContinuationPhysicalEquation.Generic

/-!
# Physical equation for every state of the same original breaking family

The universal result covers every supplied original frame family and every neck
at its original start threshold. The family consumer takes the state projection
of one supplied correction family and the region, zero and smoothness clauses
for those same states. No new family or neck threshold is chosen here.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationPhysicalEquation

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis JainFirst.Pairwise
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Square" => (ChordInterval × ChordInterval)
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))

variable {X H M Amb : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [ProperSpace X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] {form : SmoothTwoForm I M}
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]
  {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M} {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)} {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {A : FixedCoefficients incl F}


variable {preglue : ℝ → C(Square, M)}

/-- The pointwise physical equation for every smooth regional zero of the
same retained restored family, including its nonzero preglue residual. -/
def FamilyPhysicalEquation
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue) :
    Prop :=
  ∀ (R : ℝ) (hR : T.start ≤ R) (x : StripW1p δ (T.frames R hR).planes 4),
    x ∈ (T.frames R hR).tube.region →
    (T.frames R hR).sectionMap x = 0 →
    ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap ((T.frames R hR).tube.map x)) Floer.closedStrip →
    ∀ z ∈ Floer.openStrip,
      continuationNativeResidual K ((T.frames R hR).tube.map x) z = 0

/-- Every supplied admissible breaking family has the pointwise-equation
property at its original nonnegative weight and every original neck. -/
theorem familyPhysicalEquation (hδ : 0 ≤ δ)
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue) :
    FamilyPhysicalEquation T := by
  intro R hR x hx hzero hs
  exact physicalEquation_of_smooth hδ (T.frames R hR) hx hzero hs

/-- For the state projection of one supplied coherent correction family,
its literal maps solve the original s-dependent equation throughout its whole
original neck range. The zero and smoothness hypotheses are exactly the
original correction and recovery prerequisites; all states remain identical. -/
theorem original_correction_maps_equation (hδ : 0 ≤ δ)
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane input output preglue)
    (N : ℝ) (hN : T.start ≤ N)
    (states : ∀ (R : ℝ) (hR : N ≤ R), StripW1p δ (T.frames R (hN.trans hR)).planes 4)
    (hregion : ∀ R hR, states R hR ∈ (T.frames R (hN.trans hR)).tube.region)
    (hzero : ∀ R hR, (T.frames R (hN.trans hR)).sectionMap (states R hR) = 0)
    (hsmooth : ∀ R hR, ContMDiffOn 𝓘(ℝ, Point) I ∞
      (stripMap ((T.frames R (hN.trans hR)).tube.map (states R hR))) Floer.closedStrip) :
    ∀ R hR, ∀ z ∈ Floer.openStrip,
      continuationNativeResidual K ((T.frames R (hN.trans hR)).tube.map (states R hR)) z = 0 := by
  intro R hR
  exact familyPhysicalEquation hδ T R (hN.trans hR) (states R hR)
    (hregion R hR) (hzero R hR) (hsmooth R hR)

end JainFirst.Unconditional.ContinuationPhysicalEquation
