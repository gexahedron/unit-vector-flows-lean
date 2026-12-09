module

public import JainFirst.Unconditional.ContinuationSmoothRecovery.Ends

/-!
# Smooth recovery of the same original continuation maps

The output contains the literal map, the full compactified boundary tracks,
and the complete input/output chord paths. It has no equation or energy field.
`FamilySmoothRecovery` quantifies every regional zero of the supplied retained
family. A coherent correction family is a particular choice of those same
zeros; this interface neither constructs it nor changes its witnesses.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationSmoothRecovery

open JainFirst.Floer JainFirst.NativeInterface.V2 JainFirst.Analysis
  JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => ℝ × ℝ
local notation "Square" => ChordInterval × ChordInterval

variable {X H M : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [TopologicalSpace H] {I : ModelWithCorners ℝ X H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]

/-- Exactly the geometric conclusions of continuation smooth recovery for
the supplied physical map. The original boundary tracks include all four
corners, and the original chord convergence is uniform in the full time
interval. -/
structure RecoveredMap (lower upper : ChordInterval → Set M)
    (input output : C(ChordInterval, M)) (g : C(Square, M)) : Prop where
  smooth : ContMDiffOn 𝓘(ℝ, Point) I ∞ (stripMap g) Floer.closedStrip
  boundary : ∀ c, g (c, chordStart) ∈ lower c ∧ g (c, chordFinish) ∈ upper c
  ends : ∀ t, g (chordStart, t) = output t ∧ g (chordFinish, t) = input t
  limits : TendstoUniformly (fun s (t : ChordInterval) ↦ g (stripParameter s, t))
      (fun t ↦ output t) atBot ∧
    TendstoUniformly (fun s (t : ChordInterval) ↦ g (stripParameter s, t))
      (fun t ↦ input t) atTop

variable [ProperSpace X] {Amb F : Type}
  [NormedAddCommGroup Amb] [NormedSpace ℝ Amb]
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [ProperSpace (F × (Point →L[ℝ] F))]
  {form : SmoothTwoForm I M} {K : ContinuationData form} {δ : ℝ}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {input output : C(ChordInterval, M)}
  {incl : SmoothEmbedding I 𝓘(ℝ, Amb) ∞ M Amb}
  {preglue : ℝ → C(Square, M)}

/-- Recovery for every zero of every original section of one supplied
retained family, at its unchanged start, weight, radius and full region.
The family and its state are universal inputs, with no reselection. -/
def FamilySmoothRecovery
    (T : BreakingFrameFamily incl F K δ lower upper lowerBrane upperBrane
      input output preglue) : Prop :=
  ∀ (R : ℝ) (hR : T.start ≤ R) (x : StripW1p δ (T.frames R hR).planes 4),
    x ∈ (T.frames R hR).tube.region → (T.frames R hR).sectionMap x = 0 →
    RecoveredMap (I := I) lower upper input output ((T.frames R hR).tube.map x)

end JainFirst.Unconditional.ContinuationSmoothRecovery
