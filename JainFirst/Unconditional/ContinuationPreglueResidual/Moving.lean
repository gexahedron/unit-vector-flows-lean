module

public import JainFirst.Unconditional.ContinuationPreglueResidual.Compact
public import JainFirst.Unconditional.ContinuationPreglueResidual.Norm

/-!
# Residual decay in every retained breaking family

These are the final analytic estimates for both signs of breaking. They
apply to any of the original admissible frame families, including a family
subsequently retained by the equation-continuity construction. The original
weight, source coordinate, preglue, readout, frame and nonlinear section are
all unchanged. Compactness of the target is not an assumption, so the
moving selected-endpoint geometry is covered by the same theorems.
-/

@[expose] public noncomputable section

open Filter Function Manifold Set TauCeti Topology
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.Unconditional.ContinuationPreglueResidual

open JainFirst.Floer
open JainFirst.NativeInterface.V2 (BraneData)
open JainFirst.Unconditional.ContinuationBreakingPreglue
open JainFirst.Unconditional.ContinuationBreakingFrames

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Width" => Icc (0 : ℝ) 1

variable {E H M V A F : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup A] [NormedSpace ℝ A] [FiniteDimensional ℝ A]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [ProperSpace (F × (Point →L[ℝ] F))]
  {form : SmoothTwoForm I M} {P : StripData form} {L₀ L₁ : Set M}
  {K : ContinuationData form} {lower upper : ChordInterval → Set M}
  {lowerBrane upperBrane : ChordInterval → BraneData I M}
  {δ rate B : ℝ}
  {i : SmoothEmbedding I 𝓘(ℝ, A) ∞ M A}

section Negative

variable {input : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}
  {w : ContinuationStrip K lower upper input x.val} {u : Strip P x y}

/-- **Negative breaking, original retained section.** Opposite first-jet
tails of rate strictly above the retained weight give a positive residual
decay exponent `(rate - δ)/2`. The constant is fixed before the neck and
the assertion holds for every admissible original frame family. -/
theorem negative_retained_residual_exp
    (T : NegativeBreakingFrames i F lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (hgap : δ < rate) (hB : 0 < B)
    (hu : ∀ᶠ s in atTop, ∀ t ∈ Width,
      C.straight u.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight u.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight u.map) closedStrip (s, t)‖ ≤
            B * Real.exp (-(rate * s)))
    (hw : ∀ᶠ s in atBot, ∀ t ∈ Width,
      C.straight w.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight w.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight w.map) closedStrip (s, t)‖ ≤
            B * Real.exp (rate * s)) :
    0 < (rate - δ) / 2 ∧
      ∃ M₀ > (0 : ℝ), ∀ᶠ R in atTop, ∀ hR : T.start ≤ R,
        ‖(T.frames R hR).sectionMap 0‖ ≤
          M₀ * Real.exp (-(((rate - δ) / 2) * R)) := by
  refine ⟨half_pos (sub_pos.mpr hgap), ?_⟩
  obtain ⟨M₀, hM₀, hphysical⟩ := exists_negative_ambient_residual_exp C w u i
    T.preglue_at (hδ.trans_lt hgap) hB hu hw
  apply exists_restoredResidual_bound_of_ambient T.toBreakingFrameFamily hδ rate
    (fun R ↦ -(R / 2))
  · intro R hR
    rw [abs_neg, abs_of_nonneg (div_nonneg hR two_pos.le)]
  · refine ⟨M₀, hM₀, ?_⟩
    filter_upwards [hphysical] with R hR
    intro z hz
    obtain ⟨hzW, hzS⟩ := mem_residualWindow_iff.mp hz
    exact hR z hzS (by simpa only [sub_neg_eq_add] using hzW)
  · intro R hR z hz hwindow
    exact (T.preglue_at.at_length R hR).off_splice z hz
      (by simpa only [sub_neg_eq_add] using hwindow)

end Negative

section Positive

variable {output : C(ChordInterval, M)} {x y : HamiltonianChord P L₀ L₁}
  {C : ChordFlowCoordinates P L₀ L₁ x.val V}
  {w : ContinuationStrip K lower upper x.val output} {u : Strip P y x}

/-- **Positive breaking, original retained section.** The same exponent
and original weight apply to the window at `R/2`, with the continuation
component fixed and the autonomous component translated by `-R`. -/
theorem positive_retained_residual_exp
    (T : PositiveBreakingFrames i F lowerBrane upperBrane δ C w u)
    (hδ : 0 ≤ δ) (hgap : δ < rate) (hB : 0 < B)
    (hw : ∀ᶠ s in atTop, ∀ t ∈ Width,
      C.straight w.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight w.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight w.map) closedStrip (s, t)‖ ≤
            B * Real.exp (-(rate * s)))
    (hu : ∀ᶠ s in atBot, ∀ t ∈ Width,
      C.straight u.map (s, t) ∈ C.chart.source ∧
        ‖C.chart (C.straight u.map (s, t))‖ +
          ‖fderivWithin ℝ (C.chart ∘ C.straight u.map) closedStrip (s, t)‖ ≤
            B * Real.exp (rate * s)) :
    0 < (rate - δ) / 2 ∧
      ∃ M₀ > (0 : ℝ), ∀ᶠ R in atTop, ∀ hR : T.start ≤ R,
        ‖(T.frames R hR).sectionMap 0‖ ≤
          M₀ * Real.exp (-(((rate - δ) / 2) * R)) := by
  refine ⟨half_pos (sub_pos.mpr hgap), ?_⟩
  obtain ⟨M₀, hM₀, hphysical⟩ := exists_positive_ambient_residual_exp C w u i
    T.preglue_at (hδ.trans_lt hgap) hB hw hu
  apply exists_restoredResidual_bound_of_ambient T.toBreakingFrameFamily hδ rate
    (fun R ↦ R / 2)
  · intro R hR
    rw [abs_of_nonneg (div_nonneg hR two_pos.le)]
  · refine ⟨M₀, hM₀, ?_⟩
    filter_upwards [hphysical] with R hR
    intro z hz
    obtain ⟨hzW, hzS⟩ := mem_residualWindow_iff.mp hz
    exact hR z hzS hzW
  · intro R hR z hz hwindow
    exact (T.preglue_at.at_length R hR).off_splice z hz hwindow

end Positive

end JainFirst.Unconditional.ContinuationPreglueResidual
