module

public import JainFirst.Unconditional.ContinuationPreglueResidual.Main

/-!
# Explicit thresholds for the original residual contract

The paper theorem in `Main` supplies `ResidualDecay` for every required
continuation and every allowed breaking, at the original weight. Here its
eventual statement is written with an explicit admissible threshold and
the nonnegative constant requested by the recorded action. Increasing the
threshold keeps the original coefficients and every original section.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold

namespace JainFirst.Unconditional.ContinuationPreglueResidual

open JainFirst.Floer JainFirst.Floer.V4 JainFirst.NativeInterface.V2
  JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {E H M A F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]
  {form : SmoothTwoForm I M} {K : ContinuationData form}
  {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {δ : ℝ} {i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A}
  {input output : C(ChordInterval, M)} {preglue : ℝ → C(Square, M)}

/-- The recorded centre estimate, with all constants and an admissible
threshold fixed before the neck length. The section is literally that of
the supplied retained family; its target norm is the original `StripLp 4`.
-/
def CentreEstimate
    (T : BreakingFrameFamily i F K δ lower upper lowerBrane upperBrane input output preglue) :
    Prop :=
  ∃ κ > (0 : ℝ), ∃ C ≥ (0 : ℝ), ∃ R₀ : ℝ, T.start ≤ R₀ ∧
    ∀ R : ℝ, R₀ ≤ R → ∀ hR : T.start ≤ R,
      ‖(T.frames R hR).sectionMap 0‖ ≤ C * Real.exp (-(κ * R))

/-- Every residual conclusion of the paper theorem supplies the exact
quantifiers of the original action, without changing any retained datum. -/
theorem ResidualDecay.centreEstimate
    {T : BreakingFrameFamily i F K δ lower upper lowerBrane upperBrane input output preglue}
    (h : ResidualDecay T) : CentreEstimate T := by
  obtain ⟨κ, hκ, C, hC, hbound⟩ := h
  obtain ⟨R₁, hR₁⟩ := eventually_atTop.mp hbound
  refine ⟨κ, hκ, C, hC.le, max T.start R₁, le_max_left _ _, ?_⟩
  intro R hR hvalid
  exact hR₁ R ((le_max_right T.start R₁).trans hR) hvalid

/-- The estimate survives an allowed threshold increase with the same
constants, coefficients, weight and actual nonlinear sections. -/
theorem ResidualDecay.mono
    {T : BreakingFrameFamily i F K δ lower upper lowerBrane upperBrane input output preglue}
    (h : ResidualDecay T) (R₁ : ℝ) (hstart : T.start ≤ R₁) :
    ResidualDecay (T.mono R₁ hstart) := by
  obtain ⟨κ, hκ, C, hC, hbound⟩ := h
  refine ⟨κ, hκ, C, hC, ?_⟩
  filter_upwards [hbound] with R hR
  intro hvalid
  exact hR (hstart.trans hvalid)

end JainFirst.Unconditional.ContinuationPreglueResidual
