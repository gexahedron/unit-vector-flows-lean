module

public import JainFirst.Unconditional.ContinuationPreglueCloseness.TwoLevelControl

/-!
# Complementary controls at the original phase-normalized necks

The physical phase changes the autonomous reading centre by a quantity
tending to zero.  Enlarging the fixed cut by one transfers the original
three complementary controls to the phase-normalized neck.  A second,
larger original cut provides separation, so no additional neck divergence
or analytic hypothesis is required.  The source maps are unchanged.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationPreglueCloseness

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

variable {X : Type*} [PseudoMetricSpace X]

/-- Transfer the complete negative neck and both outer tails to the
signed centre of the supplied phase-normalized neck length. -/
theorem negative_complementary_control_at_necks
    (p : ℕ → ℝ → X) (a R : ℕ → ℝ) (out middle inp : X)
    (hNear : Tendsto (fun n ↦ a n + R n) atTop (𝓝 0)) {θ : ℝ}
    (hControl : ∃ C₀ > (0 : ℝ), ∀ C ≥ C₀, ∀ᶠ n in atTop,
      a n + C ≤ -C ∧
      (∀ s ≤ a n - C, dist (p n s) out < θ) ∧
      (∀ s ≥ C, dist (p n s) inp < θ) ∧
      (∀ s ∈ Icc (a n + C) (-C), dist (p n s) middle < θ)) :
    ∃ C₀ > (0 : ℝ), ∀ C ≥ C₀, ∀ᶠ n in atTop,
      -R n + C ≤ -C ∧
      (∀ s ≤ -R n - C, dist (p n s) out < θ) ∧
      (∀ s ≥ C, dist (p n s) inp < θ) ∧
      (∀ s ∈ Icc (-R n + C) (-C), dist (p n s) middle < θ) := by
  obtain ⟨C₀, hC₀, hC⟩ := hControl
  have hSmall : ∀ᶠ n in atTop, |a n + R n| < 1 := by
    simpa only [Real.dist_eq, sub_zero] using
      Metric.tendsto_nhds.1 hNear 1 zero_lt_one
  refine ⟨C₀ + 1, by linarith, fun C hCmin ↦ ?_⟩
  have hMinus : C₀ ≤ C - 1 := by linarith
  have hPlus : C₀ ≤ C + 1 := by linarith
  filter_upwards [hC (C - 1) hMinus, hC (C + 1) hPlus, hSmall]
    with n hn hm hs
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hgap := hm.1
    linarith
  · intro s hs
    exact hn.2.1 s (by linarith)
  · intro s hs
    exact hn.2.2.1 s (by linarith)
  · intro s hs
    exact hn.2.2.2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩

/-- The corresponding complete controls at the positive normalized neck
preserve the same outer chords and the same middle chord. -/
theorem positive_complementary_control_at_necks
    (p : ℕ → ℝ → X) (a R : ℕ → ℝ) (out middle inp : X)
    (hNear : Tendsto (fun n ↦ a n - R n) atTop (𝓝 0)) {θ : ℝ}
    (hControl : ∃ C₀ > (0 : ℝ), ∀ C ≥ C₀, ∀ᶠ n in atTop,
      C ≤ a n - C ∧
      (∀ s ≤ -C, dist (p n s) out < θ) ∧
      (∀ s ≥ a n + C, dist (p n s) inp < θ) ∧
      (∀ s ∈ Icc C (a n - C), dist (p n s) middle < θ)) :
    ∃ C₀ > (0 : ℝ), ∀ C ≥ C₀, ∀ᶠ n in atTop,
      C ≤ R n - C ∧
      (∀ s ≤ -C, dist (p n s) out < θ) ∧
      (∀ s ≥ R n + C, dist (p n s) inp < θ) ∧
      (∀ s ∈ Icc C (R n - C), dist (p n s) middle < θ) := by
  obtain ⟨C₀, hC₀, hC⟩ := hControl
  have hSmall : ∀ᶠ n in atTop, |a n - R n| < 1 := by
    simpa only [Real.dist_eq, sub_zero] using
      Metric.tendsto_nhds.1 hNear 1 zero_lt_one
  refine ⟨C₀ + 1, by linarith, fun C hCmin ↦ ?_⟩
  have hMinus : C₀ ≤ C - 1 := by linarith
  have hPlus : C₀ ≤ C + 1 := by linarith
  filter_upwards [hC (C - 1) hMinus, hC (C + 1) hPlus, hSmall]
    with n hn hm hs
  obtain ⟨hlo, hhi⟩ := abs_lt.1 hs
  refine ⟨?_, ?_, ?_, ?_⟩
  · have hgap := hm.1
    linarith
  · intro s hs
    exact hn.2.1 s (by linarith)
  · intro s hs
    exact hn.2.2.1 s (by linarith)
  · intro s hs
    exact hn.2.2.2 s ⟨by linarith [hs.1], by linarith [hs.2]⟩

end JainFirst.Unconditional.ContinuationPreglueCloseness
