module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassPaidTests

/-! Shape-independent padded clean test family. In particular this applies
to the exact physical half-annulus as well as to the interior annulus. -/

@[expose] public noncomputable section

open Filter MeasureTheory Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false

/-- Once the actual horizontal measure of each fixed-cut test vanishes,
paid core absorption controls the combined horizontal area and original
native density on each sufficiently cut test. Neither its topology nor
a full annular shape is used. -/
theorem NativeInteriorNeckPaidCoreControl.eventually_small_padded_test_family
    {g : ℕ → ℂ → ℝ} {allowed : ℕ → Set ℂ} {core : ℕ → ℕ → Set ℂ}
    (hPaid : NativeInteriorNeckPaidCoreControl g allowed core)
    (T : ℝ → ℝ → ℕ → Set ℂ)
    (hVolume : ∀ a b : ℝ, 0 < b →
      Tendsto (fun n ↦ volume.real (T a b n)) atTop (𝓝 0))
    (hAvoid : ∀ m, ∃ a₀ b₀ : ℝ, 0 < b₀ ∧ ∀ a ≥ a₀, ∀ b ∈ Ioo 0 b₀,
      (∀ᶠ n in atTop, T a b n ⊆ allowed n) ∧
      (∀ᶠ n in atTop, Disjoint (T a b n) (core m n))) :
    ∀ θ > 0, ∃ a₀ b₀ : ℝ, 0 < b₀ ∧ ∀ a ≥ a₀, ∀ b ∈ Ioo 0 b₀,
      ∀ᶠ n in atTop, volume.real (T a b n) + (∫ z in T a b n,g n z) < θ := by
  intro θ hθ
  obtain ⟨m,hm⟩ := hPaid (θ/2) (half_pos hθ)
  obtain ⟨a₀,b₀,hb₀,hCuts⟩ := hAvoid m
  refine ⟨a₀,b₀,hb₀,?_⟩
  intro a ha b hb
  have hVol := (hVolume a b hb.1).eventually (Iio_mem_nhds (half_pos hθ))
  have hMass := hm (hCuts a ha b hb).1 (hCuts a ha b hb).2
  filter_upwards [hVol,hMass] with n hn hMn
  change volume.real (T a b n) < θ/2 at hn
  linarith

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeInteriorNeckPaidCoreControl.eventually_small_padded_test_family' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeInteriorNeckPaidCoreControl.eventually_small_padded_test_family
