module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckBypassAttachment
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! Consume fixed-paid-core absorption with the exact clean lens tests and
two padded end bands. Growing paid tails are allowed to intersect tests. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 7600000

/-- The precise family of original source tests controlled by successive
fixed paid cores. The family (core) never needs to shrink with the
sequence index of a test. -/
def NativeInteriorNeckPaidCoreControl (g : ℕ → ℂ → ℝ) (allowed : ℕ → Set ℂ)
    (core : ℕ → ℕ → Set ℂ) : Prop :=
  ∀ θ > 0, ∃ m : ℕ, ∀ {T : ℕ → Set ℂ},
    (∀ᶠ n in atTop, T n ⊆ allowed n) →
    (∀ᶠ n in atTop, Disjoint (T n) (core m n)) →
    ∀ᶠ n in atTop, (∫ z in T n,g n z) < θ

/-- Any actual test avoiding each fixed old core has native mass tending
to zero, even when some of its original samples overlap growing tails. -/
theorem NativeInteriorNeckPaidCoreControl.tendsto_test_zero
    {g : ℕ → ℂ → ℝ} (hg₀ : ∀ n z, 0 ≤ g n z)
    {allowed : ℕ → Set ℂ} {core : ℕ → ℕ → Set ℂ}
    (hPaid : NativeInteriorNeckPaidCoreControl g allowed core)
    {T : ℕ → Set ℂ} (hAllowed : ∀ᶠ n in atTop, T n ⊆ allowed n)
    (hAvoid : ∀ m, ∀ᶠ n in atTop, Disjoint (T n) (core m n)) :
    Tendsto (fun n ↦ ∫ z in T n,g n z) atTop (𝓝 0) := by
  refine tendsto_order.2 ⟨fun a ha ↦ Eventually.of_forall fun n ↦
    ha.trans_le (integral_nonneg (hg₀ n)),fun b hb ↦ ?_⟩
  obtain ⟨m,hm⟩ := hPaid b hb
  exact hm hAllowed (hAvoid m)

/-- The two end-cut parameters may depend on the tolerance through
one sufficiently large fixed old core. It is enough that the padded
bands avoid that fixed core, not that they avoid all already represented
area. This is exactly the mass input to the finite-hole bypass with
tails when applied once for each end band. -/
theorem NativeInteriorNeckPaidCoreControl.eventually_small_padded_band
    {g : ℕ → ℂ → ℝ} {allowed : ℕ → Set ℂ} {core : ℕ → ℕ → Set ℂ}
    (hPaid : NativeInteriorNeckPaidCoreControl g allowed core)
    {c : ℕ → ℂ} {κ β : ℕ → ℝ} (hβ : ∀ n, 0 ≤ β n)
    (hβ₀ : Tendsto β atTop (𝓝 0))
    (hAvoid : ∀ m, ∃ a₀ b₀ : ℝ, 0 < b₀ ∧ ∀ a ≥ a₀, ∀ b ∈ Ioo 0 b₀,
      (∀ᶠ n in atTop, interiorNeckAnnulus (c n) (κ n*a/2) (2*(β n*b)) ⊆ allowed n) ∧
      (∀ᶠ n in atTop, Disjoint (interiorNeckAnnulus (c n) (κ n*a/2) (2*(β n*b))) (core m n))) :
    ∀ θ > 0, ∃ a₀ b₀ : ℝ, 0 < b₀ ∧ ∀ a ≥ a₀, ∀ b ∈ Ioo 0 b₀,
      ∀ᶠ n in atTop, interiorNeckPaddedBandMass (c n) (κ n*a) (β n*b) (g n) < θ := by
  intro θ hθ
  obtain ⟨m,hm⟩ := hPaid (θ/2) (half_pos hθ)
  obtain ⟨a₀,b₀,hb₀,ha⟩ := hAvoid m
  refine ⟨a₀,b₀,hb₀,?_⟩
  intro a haa b hb
  let B (n : ℕ) := interiorNeckAnnulus (c n) (κ n*a/2) (2*(β n*b))
  have hMass : ∀ᶠ n in atTop, (∫ z in B n,g n z) < θ/2 := hm (ha a haa b hb).1 (ha a haa b hb).2
  have hUpper : Tendsto (fun n ↦ (2*(β n*b))^2*Real.pi) atTop (𝓝 0) := by
    simpa only [zero_mul,mul_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] using
      ((((hβ₀.mul_const b).const_mul 2).pow 2).mul_const Real.pi)
  filter_upwards [hMass,hUpper.eventually (Iio_mem_nhds (half_pos hθ))] with n hn hbN
  have hC : B n ⊆ closedBall (c n) (2*(β n*b)) := fun z hz ↦ by
    rw [mem_closedBall,dist_eq_norm]
    exact hz.2
  have hVol : volume.real (B n) ≤ (2*(β n*b))^2*Real.pi := by
    refine (measureReal_mono hC measure_closedBall_lt_top.ne).trans_eq ?_
    rw [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal (mul_nonneg (by norm_num) (mul_nonneg (hβ n) hb.1.le))]
    simp
  change volume.real (B n) + (∫ z in B n,g n z) < θ
  change (2*(β n*b))^2*Real.pi < θ/2 at hbN
  linarith

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeInteriorNeckPaidCoreControl.tendsto_test_zero' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeInteriorNeckPaidCoreControl.tendsto_test_zero

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.NativeInteriorNeckPaidCoreControl.eventually_small_padded_band' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.NativeInteriorNeckPaidCoreControl.eventually_small_padded_band
