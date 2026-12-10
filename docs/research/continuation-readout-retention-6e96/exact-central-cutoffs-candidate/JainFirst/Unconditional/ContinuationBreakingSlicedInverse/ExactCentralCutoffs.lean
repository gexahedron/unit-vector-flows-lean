module

public import JainFirst.Native.StripAnalysis.StripThreePieceCutoffs
import all JainFirst.Native.StripAnalysis.StripThreePieceCutoffs

/-!
# Auxiliary cuts with an exact central support

These scalar cuts move only the analytic partition. The original preglue,
frames, phase tests and correction family are not arguments of this file.

For a negative breaking, the central guard is supported strictly inside
`s > -R / 2 + 1` once `64 ≤ R`. The ordinary guard is supported in
`s < -R / 4`. Positive breaking uses reflection in the source coordinate.

This is an uncompiled research candidate. It establishes cutoff geometry,
not a native frame identity, trace map, operator inverse or weighted
translation isometry.
-/

@[expose] public noncomputable section

open Filter Function Set
open TauCeti.Floer JainFirst.StripGluing
open scoped ContDiff Topology

namespace JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000

/-- The negative ordinary target weight. Its complement is the central weight. -/
def negativeWeight (R s : ℝ) : ℝ :=
  neckCutoff (R / 16) (s + 3 * R / 8)

/-- A larger ordinary source guard, still strictly left of `-R / 4`. -/
def negativeOrdinaryGuard (R s : ℝ) : ℝ :=
  neckCutoff (R / 64) (s + 19 * R / 64)

/-- A central source guard contained in the exact central physical region. -/
def negativeCentralGuard (R s : ℝ) : ℝ :=
  1 - neckCutoff (R / 64) (s + 29 * R / 64)

/-- Positive breaking reflects the same ordinary target weight. -/
def positiveWeight (R s : ℝ) : ℝ := negativeWeight R (-s)

def positiveOrdinaryGuard (R s : ℝ) : ℝ := negativeOrdinaryGuard R (-s)

def positiveCentralGuard (R s : ℝ) : ℝ := negativeCentralGuard R (-s)

theorem negativeWeight_eq_one {R s : ℝ} (hR : 0 < R)
    (hs : s ≤ -7 * R / 16) : negativeWeight R s = 1 :=
  neckCutoff_eq_one_of_le (by positivity) (by linarith)

theorem negativeWeight_eq_zero {R s : ℝ} (hR : 0 < R)
    (hs : -5 * R / 16 ≤ s) : negativeWeight R s = 0 :=
  neckCutoff_eq_zero_of_le (by positivity) (by linarith)

theorem negativeOrdinaryGuard_eq_one {R s : ℝ} (hR : 0 < R)
    (hs : s ≤ -5 * R / 16) : negativeOrdinaryGuard R s = 1 :=
  neckCutoff_eq_one_of_le (by positivity) (by linarith)

theorem negativeOrdinaryGuard_eq_zero {R s : ℝ} (hR : 0 < R)
    (hs : -9 * R / 32 ≤ s) : negativeOrdinaryGuard R s = 0 :=
  neckCutoff_eq_zero_of_le (by positivity) (by linarith)

theorem negativeCentralGuard_eq_zero {R s : ℝ} (hR : 0 < R)
    (hs : s ≤ -15 * R / 32) : negativeCentralGuard R s = 0 := by
  unfold negativeCentralGuard
  rw [neckCutoff_eq_one_of_le (by positivity : 0 < R / 64) (by linarith),
    sub_self]

theorem negativeCentralGuard_eq_one {R s : ℝ} (hR : 0 < R)
    (hs : -7 * R / 16 ≤ s) : negativeCentralGuard R s = 1 := by
  unfold negativeCentralGuard
  rw [neckCutoff_eq_zero_of_le (by positivity : 0 < R / 64) (by linarith),
    sub_zero]

/-- Every scalar multiplier lies in the closed unit interval. -/
theorem negative_mem_Icc (R s : ℝ) :
    negativeWeight R s ∈ Icc (0 : ℝ) 1 ∧
    1 - negativeWeight R s ∈ Icc (0 : ℝ) 1 ∧
    negativeOrdinaryGuard R s ∈ Icc (0 : ℝ) 1 ∧
    negativeCentralGuard R s ∈ Icc (0 : ℝ) 1 := by
  have hw := neckCutoff_mem_Icc (R / 16) (s + 3 * R / 8)
  have h₀ := neckCutoff_mem_Icc (R / 64) (s + 19 * R / 64)
  have h₁ := neckCutoff_mem_Icc (R / 64) (s + 29 * R / 64)
  exact ⟨hw, ⟨sub_nonneg.mpr hw.2, sub_le_self _ hw.1⟩, h₀,
    ⟨sub_nonneg.mpr h₁.2, sub_le_self _ h₁.1⟩⟩

theorem positive_mem_Icc (R s : ℝ) :
    positiveWeight R s ∈ Icc (0 : ℝ) 1 ∧
    1 - positiveWeight R s ∈ Icc (0 : ℝ) 1 ∧
    positiveOrdinaryGuard R s ∈ Icc (0 : ℝ) 1 ∧
    positiveCentralGuard R s ∈ Icc (0 : ℝ) 1 :=
  negative_mem_Icc R (-s)

/-- Each source guard equals one wherever its own target weight is nonzero. -/
theorem negative_guards_eq_one_of_nonzero {R : ℝ} (hR : 0 < R) (s : ℝ) :
    (negativeWeight R s ≠ 0 → negativeOrdinaryGuard R s = 1) ∧
    (1 - negativeWeight R s ≠ 0 → negativeCentralGuard R s = 1) := by
  constructor
  · intro hs
    have hs' : s < -5 * R / 16 :=
      lt_of_not_ge (fun h ↦ hs (negativeWeight_eq_zero hR h))
    exact negativeOrdinaryGuard_eq_one hR hs'.le
  · intro hs
    have hs' : -7 * R / 16 < s := lt_of_not_ge fun h ↦ hs (by
      rw [negativeWeight_eq_one hR h, sub_self])
    exact negativeCentralGuard_eq_one hR hs'.le

theorem negative_guard_products {R : ℝ} (hR : 0 < R) (s : ℝ) :
    negativeOrdinaryGuard R s * negativeWeight R s = negativeWeight R s ∧
    negativeCentralGuard R s * (1 - negativeWeight R s) =
      1 - negativeWeight R s := by
  constructor
  · by_cases hs : negativeWeight R s = 0
    · rw [hs, mul_zero]
    · rw [(negative_guards_eq_one_of_nonzero hR s).1 hs, one_mul]
  · by_cases hs : 1 - negativeWeight R s = 0
    · rw [hs, mul_zero]
    · rw [(negative_guards_eq_one_of_nonzero hR s).2 hs, one_mul]

/-- The guarded target partition is exactly one at every source coordinate. -/
theorem negative_partition {R : ℝ} (hR : 0 < R) (s : ℝ) :
    negativeOrdinaryGuard R s * negativeWeight R s +
      negativeCentralGuard R s * (1 - negativeWeight R s) = 1 := by
  rw [(negative_guard_products hR s).1, (negative_guard_products hR s).2]
  ring

theorem positive_guard_products {R : ℝ} (hR : 0 < R) (s : ℝ) :
    positiveOrdinaryGuard R s * positiveWeight R s = positiveWeight R s ∧
    positiveCentralGuard R s * (1 - positiveWeight R s) =
      1 - positiveWeight R s :=
  negative_guard_products hR (-s)

theorem positive_partition {R : ℝ} (hR : 0 < R) (s : ℝ) :
    positiveOrdinaryGuard R s * positiveWeight R s +
      positiveCentralGuard R s * (1 - positiveWeight R s) = 1 :=
  negative_partition hR (-s)

/-- Closed supports, including all transition endpoints. -/
theorem negative_tsupport {R : ℝ} (hR : 0 < R) :
    tsupport (negativeWeight R) ⊆ Iic (-5 * R / 16) ∧
    tsupport (fun s ↦ 1 - negativeWeight R s) ⊆ Ici (-7 * R / 16) ∧
    tsupport (negativeOrdinaryGuard R) ⊆ Iic (-9 * R / 32) ∧
    tsupport (negativeCentralGuard R) ⊆ Ici (-15 * R / 32) := by
  refine ⟨closure_minimal ?_ isClosed_Iic, closure_minimal ?_ isClosed_Ici,
    closure_minimal ?_ isClosed_Iic, closure_minimal ?_ isClosed_Ici⟩
  · intro s hs
    change negativeWeight R s ≠ 0 at hs
    exact (lt_of_not_ge fun h ↦ hs (negativeWeight_eq_zero hR h)).le
  · intro s hs
    change 1 - negativeWeight R s ≠ 0 at hs
    exact le_of_not_gt fun h ↦ hs (by
      rw [negativeWeight_eq_one hR h.le, sub_self])
  · intro s hs
    change negativeOrdinaryGuard R s ≠ 0 at hs
    exact (lt_of_not_ge fun h ↦ hs (negativeOrdinaryGuard_eq_zero hR h)).le
  · intro s hs
    change negativeCentralGuard R s ≠ 0 at hs
    exact le_of_not_gt fun h ↦ hs (negativeCentralGuard_eq_zero hR h.le)

theorem positive_tsupport {R : ℝ} (hR : 0 < R) :
    tsupport (positiveWeight R) ⊆ Ici (5 * R / 16) ∧
    tsupport (fun s ↦ 1 - positiveWeight R s) ⊆ Iic (7 * R / 16) ∧
    tsupport (positiveOrdinaryGuard R) ⊆ Ici (9 * R / 32) ∧
    tsupport (positiveCentralGuard R) ⊆ Iic (15 * R / 32) := by
  refine ⟨closure_minimal ?_ isClosed_Ici, closure_minimal ?_ isClosed_Iic,
    closure_minimal ?_ isClosed_Ici, closure_minimal ?_ isClosed_Iic⟩
  · intro s hs
    change negativeWeight R (-s) ≠ 0 at hs
    exact le_of_not_gt fun h ↦ hs (negativeWeight_eq_zero hR (by linarith))
  · intro s hs
    change 1 - negativeWeight R (-s) ≠ 0 at hs
    exact le_of_not_gt fun h ↦ hs (by
      rw [negativeWeight_eq_one hR (by linarith), sub_self])
  · intro s hs
    change negativeOrdinaryGuard R (-s) ≠ 0 at hs
    exact le_of_not_gt fun h ↦ hs (negativeOrdinaryGuard_eq_zero hR (by linarith))
  · intro s hs
    change negativeCentralGuard R (-s) ≠ 0 at hs
    exact le_of_not_gt fun h ↦ hs (negativeCentralGuard_eq_zero hR (by linarith))

/-- The entire closed central supports lie strictly in the exact central region. -/
theorem negative_support_domains {R : ℝ} (hR : 64 ≤ R) :
    tsupport (negativeWeight R) ⊆ Iio (-R / 4) ∧
    tsupport (fun s ↦ 1 - negativeWeight R s) ⊆ Ioi (-R / 2 + 1) ∧
    tsupport (negativeOrdinaryGuard R) ⊆ Iio (-R / 4) ∧
    tsupport (negativeCentralGuard R) ⊆ Ioi (-R / 2 + 1) := by
  obtain ⟨hw, hc, h₀, h₁⟩ := negative_tsupport (show 0 < R by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    have hs' : s ≤ -5 * R / 16 := hw hs
    change s < -R / 4
    linarith
  · intro s hs
    have hs' : -7 * R / 16 ≤ s := hc hs
    change -R / 2 + 1 < s
    linarith
  · intro s hs
    have hs' : s ≤ -9 * R / 32 := h₀ hs
    change s < -R / 4
    linarith
  · intro s hs
    have hs' : -15 * R / 32 ≤ s := h₁ hs
    change -R / 2 + 1 < s
    linarith

theorem positive_support_domains {R : ℝ} (hR : 64 ≤ R) :
    tsupport (positiveWeight R) ⊆ Ioi (R / 4) ∧
    tsupport (fun s ↦ 1 - positiveWeight R s) ⊆ Iio (R / 2 - 1) ∧
    tsupport (positiveOrdinaryGuard R) ⊆ Ioi (R / 4) ∧
    tsupport (positiveCentralGuard R) ⊆ Iio (R / 2 - 1) := by
  obtain ⟨hw, hc, h₀, h₁⟩ := positive_tsupport (show 0 < R by linarith)
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro s hs
    have hs' : 5 * R / 16 ≤ s := hw hs
    change R / 4 < s
    linarith
  · intro s hs
    have hs' : s ≤ 7 * R / 16 := hc hs
    change s < R / 2 - 1
    linarith
  · intro s hs
    have hs' : 9 * R / 32 ≤ s := h₀ hs
    change R / 4 < s
    linarith
  · intro s hs
    have hs' : s ≤ 15 * R / 32 := h₁ hs
    change s < R / 2 - 1
    linarith

end JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs
