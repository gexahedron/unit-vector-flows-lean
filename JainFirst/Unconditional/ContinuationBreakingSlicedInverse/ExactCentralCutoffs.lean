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


private theorem contDiff_shifted_neck (r c : ℝ) :
    ContDiff ℝ ∞ (fun s : ℝ ↦ neckCutoff r (s + c)) :=
  (contDiff_pregluingCutoff.comp (contDiff_id.div_const r)).comp
    (contDiff_id.add contDiff_const)

theorem contDiff_negative (R : ℝ) :
    ContDiff ℝ ∞ (negativeWeight R) ∧
    ContDiff ℝ ∞ (fun s ↦ 1 - negativeWeight R s) ∧
    ContDiff ℝ ∞ (negativeOrdinaryGuard R) ∧
    ContDiff ℝ ∞ (negativeCentralGuard R) := by
  exact ⟨contDiff_shifted_neck _ _,
    contDiff_const.sub (contDiff_shifted_neck _ _),
    contDiff_shifted_neck _ _,
    contDiff_const.sub (contDiff_shifted_neck _ _)⟩

theorem contDiff_positive (R : ℝ) :
    ContDiff ℝ ∞ (positiveWeight R) ∧
    ContDiff ℝ ∞ (fun s ↦ 1 - positiveWeight R s) ∧
    ContDiff ℝ ∞ (positiveOrdinaryGuard R) ∧
    ContDiff ℝ ∞ (positiveCentralGuard R) := by
  obtain ⟨hw, hc, h₀, h₁⟩ := contDiff_negative R
  exact ⟨hw.comp contDiff_id.neg, hc.comp contDiff_id.neg,
    h₀.comp contDiff_id.neg, h₁.comp contDiff_id.neg⟩

private theorem abs_deriv_shifted_neck_le (r c s : ℝ) :
    |deriv (fun t : ℝ ↦ neckCutoff r (t + c)) s| ≤
      cutoffDerivativeBound / |r| := by
  have hd : HasDerivAt (fun t : ℝ ↦ neckCutoff r (t + c))
      (deriv (neckCutoff r) (s + c)) s := by
    simpa only [one_mul, mul_one] using hasDerivAt_shifted_neckCutoff r 1 c s
  rw [hd.deriv]
  exact abs_deriv_neckCutoff_le r (s + c)

private theorem deriv_complement (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    deriv (fun t ↦ 1 - f t) s = -deriv f s := by
  have hd := (hasDerivAt_const s (1 : ℝ)).sub
    ((hf.differentiable (by norm_num) s).hasDerivAt)
  simpa only [Pi.sub_def, zero_sub] using hd.deriv

private theorem deriv_reflection (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) (s : ℝ) :
    deriv (fun t ↦ f (-t)) s = -deriv f (-s) := by
  have hd := ((hf.differentiable (by norm_num) (-s)).hasDerivAt).comp s
    ((hasDerivAt_id s).neg)
  simpa only [Function.comp_def, id_eq, mul_neg, mul_one] using hd.deriv

/-- Bounds use the fixed production cutoff constant, before any choice of neck. -/
theorem abs_deriv_negative_le {R : ℝ} (hR : 0 < R) (s : ℝ) :
    |deriv (negativeWeight R) s| ≤ 16 * cutoffDerivativeBound / R ∧
    |deriv (fun t ↦ 1 - negativeWeight R t) s| ≤
      16 * cutoffDerivativeBound / R ∧
    |deriv (negativeOrdinaryGuard R) s| ≤ 64 * cutoffDerivativeBound / R ∧
    |deriv (negativeCentralGuard R) s| ≤ 64 * cutoffDerivativeBound / R := by
  have hw : |deriv (negativeWeight R) s| ≤ 16 * cutoffDerivativeBound / R := by
    have h := abs_deriv_shifted_neck_le (R / 16) (3 * R / 8) s
    rw [abs_of_pos (by positivity : 0 < R / 16)] at h
    change |deriv (fun t : ℝ ↦ neckCutoff (R / 16) (t + 3 * R / 8)) s| ≤ _
    convert h using 1
    field_simp
  have h₀ : |deriv (negativeOrdinaryGuard R) s| ≤
      64 * cutoffDerivativeBound / R := by
    have h := abs_deriv_shifted_neck_le (R / 64) (19 * R / 64) s
    rw [abs_of_pos (by positivity : 0 < R / 64)] at h
    change |deriv (fun t : ℝ ↦ neckCutoff (R / 64) (t + 19 * R / 64)) s| ≤ _
    convert h using 1
    field_simp
  have h₁ : |deriv (fun t : ℝ ↦ neckCutoff (R / 64) (t + 29 * R / 64)) s| ≤
      64 * cutoffDerivativeBound / R := by
    have h := abs_deriv_shifted_neck_le (R / 64) (29 * R / 64) s
    rw [abs_of_pos (by positivity : 0 < R / 64)] at h
    convert h using 1
    field_simp
  refine ⟨hw, ?_, h₀, ?_⟩
  · rw [deriv_complement _ (contDiff_negative R).1, abs_neg]
    exact hw
  · change |deriv (fun t ↦ 1 - neckCutoff (R / 64) (t + 29 * R / 64)) s| ≤ _
    rw [deriv_complement _ (contDiff_shifted_neck _ _), abs_neg]
    exact h₁

theorem abs_deriv_positive_le {R : ℝ} (hR : 0 < R) (s : ℝ) :
    |deriv (positiveWeight R) s| ≤ 16 * cutoffDerivativeBound / R ∧
    |deriv (fun t ↦ 1 - positiveWeight R t) s| ≤
      16 * cutoffDerivativeBound / R ∧
    |deriv (positiveOrdinaryGuard R) s| ≤ 64 * cutoffDerivativeBound / R ∧
    |deriv (positiveCentralGuard R) s| ≤ 64 * cutoffDerivativeBound / R := by
  obtain ⟨hw, hc, h₀, h₁⟩ := abs_deriv_negative_le hR (-s)
  obtain ⟨hwc, hcc, h₀c, h₁c⟩ := contDiff_negative R
  refine ⟨?_, ?_, ?_, ?_⟩
  · change |deriv (fun t ↦ negativeWeight R (-t)) s| ≤ _
    rw [deriv_reflection _ hwc, abs_neg]
    exact hw
  · change |deriv (fun t ↦ (fun u ↦ 1 - negativeWeight R u) (-t)) s| ≤ _
    rw [deriv_reflection _ hcc, abs_neg]
    exact hc
  · change |deriv (fun t ↦ negativeOrdinaryGuard R (-t)) s| ≤ _
    rw [deriv_reflection _ h₀c, abs_neg]
    exact h₀
  · change |deriv (fun t ↦ negativeCentralGuard R (-t)) s| ≤ _
    rw [deriv_reflection _ h₁c, abs_neg]
    exact h₁

private theorem tsupport_deriv_subset_of_plateaus
    (f : ℝ → ℝ) {a b c₀ c₁ : ℝ}
    (h₀ : ∀ s, s ≤ a → f s = c₀)
    (h₁ : ∀ s, b ≤ s → f s = c₁) :
    tsupport (deriv f) ⊆ Icc a b := by
  refine closure_minimal ?_ isClosed_Icc
  intro s hs
  change deriv f s ≠ 0 at hs
  constructor
  · exact le_of_not_gt fun h ↦ hs (by
      have he : f =ᶠ[𝓝 s] (fun _ : ℝ ↦ c₀) := by
        filter_upwards [Iio_mem_nhds h] with t ht
        exact h₀ t ht.le
      exact he.deriv_eq.trans (deriv_const _ _))
  · exact le_of_not_gt fun h ↦ hs (by
      have he : f =ᶠ[𝓝 s] (fun _ : ℝ ↦ c₁) := by
        filter_upwards [Ioi_mem_nhds h] with t ht
        exact h₁ t ht.le
      exact he.deriv_eq.trans (deriv_const _ _))

/-- All derivative supports lie in the literal transition intervals. -/
theorem negative_derivative_tsupport {R : ℝ} (hR : 0 < R) :
    tsupport (deriv (negativeWeight R)) ⊆ Icc (-7 * R / 16) (-5 * R / 16) ∧
    tsupport (deriv (fun s ↦ 1 - negativeWeight R s)) ⊆
      Icc (-7 * R / 16) (-5 * R / 16) ∧
    tsupport (deriv (negativeOrdinaryGuard R)) ⊆
      Icc (-5 * R / 16) (-9 * R / 32) ∧
    tsupport (deriv (negativeCentralGuard R)) ⊆
      Icc (-15 * R / 32) (-7 * R / 16) := by
  refine ⟨tsupport_deriv_subset_of_plateaus _ (c₀ := 1) (c₁ := 0) ?_ ?_,
    tsupport_deriv_subset_of_plateaus _ (c₀ := 0) (c₁ := 1) ?_ ?_,
    tsupport_deriv_subset_of_plateaus _ (c₀ := 1) (c₁ := 0) ?_ ?_,
    tsupport_deriv_subset_of_plateaus _ (c₀ := 0) (c₁ := 1) ?_ ?_⟩
  · exact fun s hs ↦ negativeWeight_eq_one hR hs
  · exact fun s hs ↦ negativeWeight_eq_zero hR hs
  · intro s hs
    rw [negativeWeight_eq_one hR hs, sub_self]
  · intro s hs
    rw [negativeWeight_eq_zero hR hs, sub_zero]
  · exact fun s hs ↦ negativeOrdinaryGuard_eq_one hR hs
  · exact fun s hs ↦ negativeOrdinaryGuard_eq_zero hR hs
  · exact fun s hs ↦ negativeCentralGuard_eq_zero hR hs
  · exact fun s hs ↦ negativeCentralGuard_eq_one hR hs

theorem positive_derivative_tsupport {R : ℝ} (hR : 0 < R) :
    tsupport (deriv (positiveWeight R)) ⊆ Icc (5 * R / 16) (7 * R / 16) ∧
    tsupport (deriv (fun s ↦ 1 - positiveWeight R s)) ⊆
      Icc (5 * R / 16) (7 * R / 16) ∧
    tsupport (deriv (positiveOrdinaryGuard R)) ⊆
      Icc (9 * R / 32) (5 * R / 16) ∧
    tsupport (deriv (positiveCentralGuard R)) ⊆
      Icc (7 * R / 16) (15 * R / 32) := by
  refine ⟨tsupport_deriv_subset_of_plateaus _ (c₀ := 0) (c₁ := 1) ?_ ?_,
    tsupport_deriv_subset_of_plateaus _ (c₀ := 1) (c₁ := 0) ?_ ?_,
    tsupport_deriv_subset_of_plateaus _ (c₀ := 0) (c₁ := 1) ?_ ?_,
    tsupport_deriv_subset_of_plateaus _ (c₀ := 1) (c₁ := 0) ?_ ?_⟩
  · intro s hs
    exact negativeWeight_eq_zero hR (by linarith)
  · intro s hs
    exact negativeWeight_eq_one hR (by linarith)
  · intro s hs
    change 1 - negativeWeight R (-s) = _
    rw [negativeWeight_eq_zero hR (by linarith), sub_zero]
  · intro s hs
    change 1 - negativeWeight R (-s) = _
    rw [negativeWeight_eq_one hR (by linarith), sub_self]
  · intro s hs
    exact negativeOrdinaryGuard_eq_zero hR (by linarith)
  · intro s hs
    exact negativeOrdinaryGuard_eq_one hR (by linarith)
  · intro s hs
    exact negativeCentralGuard_eq_one hR (by linarith)
  · intro s hs
    exact negativeCentralGuard_eq_zero hR (by linarith)

/-- Lifting a scalar cutoff to the strip preserves its closed source support. -/
theorem tsupport_longitudinal_subset (f : ℝ → ℝ) :
    tsupport (fun z : ℝ × ℝ ↦ f z.1) ⊆ Prod.fst ⁻¹' tsupport f := by
  refine closure_minimal ?_ ((isClosed_tsupport f).preimage continuous_fst)
  intro z hz
  change z.1 ∈ tsupport f
  exact subset_closure hz

theorem contDiff_longitudinal (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f) :
    ContDiff ℝ ∞ (fun z : ℝ × ℝ ↦ f z.1) :=
  hf.comp contDiff_fst

/-- The one-dimensional derivative bound is the required full strip-source bound. -/
theorem norm_fderiv_longitudinal_le (f : ℝ → ℝ) (hf : ContDiff ℝ ∞ f)
    {B : ℝ} (hB : ∀ s, |deriv f s| ≤ B) (z : ℝ × ℝ) :
    ‖fderiv ℝ (fun w : ℝ × ℝ ↦ f w.1) z‖ ≤ B := by
  have hfst : HasFDerivAt (fun w : ℝ × ℝ ↦ w.1)
      (ContinuousLinearMap.fst ℝ ℝ ℝ) z :=
    (ContinuousLinearMap.fst ℝ ℝ ℝ).hasFDerivAt
  have hd := ((hf.differentiable (by norm_num) z.1).hasFDerivAt).comp z hfst
  change HasFDerivAt (fun w : ℝ × ℝ ↦ f w.1)
    ((fderiv ℝ f z.1).comp (ContinuousLinearMap.fst ℝ ℝ ℝ)) z at hd
  rw [hd.fderiv]
  calc
    _ ≤ ‖fderiv ℝ f z.1‖ * ‖ContinuousLinearMap.fst ℝ ℝ ℝ‖ :=
      ContinuousLinearMap.opNorm_comp_le _ _
    _ ≤ ‖fderiv ℝ f z.1‖ * 1 :=
      mul_le_mul_of_nonneg_left (ContinuousLinearMap.norm_fst_le ..) (norm_nonneg _)
    _ = |deriv f z.1| := by
      rw [mul_one, ← norm_deriv_eq_norm_fderiv, Real.norm_eq_abs]
    _ ≤ B := hB z.1


/-- The guard plateaus also contain the closed supports of their target weights. -/
theorem negative_guards_eq_one_on_tsupport {R : ℝ} (hR : 0 < R) :
    (∀ s ∈ tsupport (negativeWeight R), negativeOrdinaryGuard R s = 1) ∧
    (∀ s ∈ tsupport (fun t ↦ 1 - negativeWeight R t),
      negativeCentralGuard R s = 1) := by
  obtain ⟨hw, hc, _, _⟩ := negative_tsupport hR
  exact ⟨fun s hs ↦ negativeOrdinaryGuard_eq_one hR (hw hs),
    fun s hs ↦ negativeCentralGuard_eq_one hR (hc hs)⟩

theorem positive_guards_eq_one_on_tsupport {R : ℝ} (hR : 0 < R) :
    (∀ s ∈ tsupport (positiveWeight R), positiveOrdinaryGuard R s = 1) ∧
    (∀ s ∈ tsupport (fun t ↦ 1 - positiveWeight R t),
      positiveCentralGuard R s = 1) := by
  obtain ⟨hw, hc, _, _⟩ := positive_tsupport hR
  constructor
  · intro s hs
    have hs' : 5 * R / 16 ≤ s := hw hs
    exact negativeOrdinaryGuard_eq_one hR (by linarith)
  · intro s hs
    have hs' : s ≤ 7 * R / 16 := hc hs
    exact negativeCentralGuard_eq_one hR (by linarith)

/-- Exact open domains for all four actual strip cutoffs. -/
theorem negative_strip_support_domains {R : ℝ} (hR : 64 ≤ R) :
    tsupport (fun z : ℝ × ℝ ↦ negativeWeight R z.1) ⊆
      {z | z.1 < -R / 4} ∧
    tsupport (fun z : ℝ × ℝ ↦ 1 - negativeWeight R z.1) ⊆
      {z | -R / 2 + 1 < z.1} ∧
    tsupport (fun z : ℝ × ℝ ↦ negativeOrdinaryGuard R z.1) ⊆
      {z | z.1 < -R / 4} ∧
    tsupport (fun z : ℝ × ℝ ↦ negativeCentralGuard R z.1) ⊆
      {z | -R / 2 + 1 < z.1} := by
  obtain ⟨hw, hc, h₀, h₁⟩ := negative_support_domains hR
  exact ⟨fun z hz ↦ hw (tsupport_longitudinal_subset _ hz),
    fun z hz ↦ hc (tsupport_longitudinal_subset _ hz),
    fun z hz ↦ h₀ (tsupport_longitudinal_subset _ hz),
    fun z hz ↦ h₁ (tsupport_longitudinal_subset _ hz)⟩

theorem positive_strip_support_domains {R : ℝ} (hR : 64 ≤ R) :
    tsupport (fun z : ℝ × ℝ ↦ positiveWeight R z.1) ⊆
      {z | R / 4 < z.1} ∧
    tsupport (fun z : ℝ × ℝ ↦ 1 - positiveWeight R z.1) ⊆
      {z | z.1 < R / 2 - 1} ∧
    tsupport (fun z : ℝ × ℝ ↦ positiveOrdinaryGuard R z.1) ⊆
      {z | R / 4 < z.1} ∧
    tsupport (fun z : ℝ × ℝ ↦ positiveCentralGuard R z.1) ⊆
      {z | z.1 < R / 2 - 1} := by
  obtain ⟨hw, hc, h₀, h₁⟩ := positive_support_domains hR
  exact ⟨fun z hz ↦ hw (tsupport_longitudinal_subset _ hz),
    fun z hz ↦ hc (tsupport_longitudinal_subset _ hz),
    fun z hz ↦ h₀ (tsupport_longitudinal_subset _ hz),
    fun z hz ↦ h₁ (tsupport_longitudinal_subset _ hz)⟩

private theorem negative_plateau_of_le {R s : ℝ} (hR : 0 < R)
    (hs : s ≤ -15 * R / 32) :
    negativeWeight R s = 1 ∧ negativeOrdinaryGuard R s = 1 ∧
      negativeCentralGuard R s = 0 :=
  ⟨negativeWeight_eq_one hR (by linarith),
    negativeOrdinaryGuard_eq_one hR (by linarith),
    negativeCentralGuard_eq_zero hR hs⟩

/-- The whole original unit-width negative physical splice stays on the
ordinary scalar plateau. No map equality is inferred from this fact. -/
theorem negative_splice_plateau {R s : ℝ} (hR : 64 ≤ R)
    (hs : |s + R / 2| ≤ 1) :
    negativeWeight R s = 1 ∧ negativeOrdinaryGuard R s = 1 ∧
      negativeCentralGuard R s = 0 := by
  apply negative_plateau_of_le (show 0 < R by linarith)
  have hs' := (abs_le.mp hs).2
  linarith

theorem positive_splice_plateau {R s : ℝ} (hR : 64 ≤ R)
    (hs : |s - R / 2| ≤ 1) :
    positiveWeight R s = 1 ∧ positiveOrdinaryGuard R s = 1 ∧
      positiveCentralGuard R s = 0 := by
  apply negative_plateau_of_le (show 0 < R by linarith)
  have hs' := (abs_le.mp hs).1
  linarith

/-- This threshold is for scalar plateau values, not physical ordinary equality. -/
theorem negative_phase_plateau {R S s : ℝ} (hR : max 64 (2 * S) ≤ R)
    (hs : |s + R| ≤ S) :
    negativeWeight R s = 1 ∧ negativeOrdinaryGuard R s = 1 ∧
      negativeCentralGuard R s = 0 := by
  have h64 : 64 ≤ R := (le_max_left 64 (2 * S)).trans hR
  have hS : 2 * S ≤ R := (le_max_right 64 (2 * S)).trans hR
  apply negative_plateau_of_le (show 0 < R by linarith)
  have hs' := (abs_le.mp hs).2
  linarith

theorem positive_phase_plateau {R S s : ℝ} (hR : max 64 (2 * S) ≤ R)
    (hs : |s - R| ≤ S) :
    positiveWeight R s = 1 ∧ positiveOrdinaryGuard R s = 1 ∧
      positiveCentralGuard R s = 0 := by
  have h64 : 64 ≤ R := (le_max_left 64 (2 * S)).trans hR
  have hS : 2 * S ≤ R := (le_max_right 64 (2 * S)).trans hR
  apply negative_plateau_of_le (show 0 < R by linarith)
  have hs' := (abs_le.mp hs).1
  linarith

/-- The same original compact phase support, shifted by the ordinary +R map. -/
theorem negative_original_phase_support_plateau (κ : (ℝ × ℝ) → ℝ) {R S : ℝ}
    (hS : ∀ w ∈ tsupport κ, |w.1| ≤ S) (hR : max 64 (2 * S) ≤ R)
    (z : ℝ × ℝ) (hz : z + (R, 0) ∈ tsupport κ) :
    negativeWeight R z.1 = 1 ∧ negativeOrdinaryGuard R z.1 = 1 ∧
      negativeCentralGuard R z.1 = 0 := by
  apply negative_phase_plateau hR
  simpa only [Prod.fst_add] using hS (z + (R, 0)) hz

/-- The reflected statement uses the actual ordinary -R shift. -/
theorem positive_original_phase_support_plateau (κ : (ℝ × ℝ) → ℝ) {R S : ℝ}
    (hS : ∀ w ∈ tsupport κ, |w.1| ≤ S) (hR : max 64 (2 * S) ≤ R)
    (z : ℝ × ℝ) (hz : z + (-R, 0) ∈ tsupport κ) :
    positiveWeight R z.1 = 1 ∧ positiveOrdinaryGuard R z.1 = 1 ∧
      positiveCentralGuard R z.1 = 0 := by
  apply positive_phase_plateau hR
  simpa only [Prod.fst_add, sub_eq_add_neg] using hS (z + (-R, 0)) hz

/-- The extra constant margin is needed for a whole phase window to lie
strictly in the original ordinary collar. This remains a scalar domain fact. -/
theorem negative_phase_strict_ordinary_domain {R S s : ℝ}
    (hR : max 64 (2 * S + 4) ≤ R) (hs : |s + R| ≤ S) :
    s ≤ -R / 2 - 2 ∧ s < -R / 2 - 1 := by
  have hS : 2 * S + 4 ≤ R := (le_max_right 64 (2 * S + 4)).trans hR
  have hs' := (abs_le.mp hs).2
  constructor <;> linarith

theorem positive_phase_strict_ordinary_domain {R S s : ℝ}
    (hR : max 64 (2 * S + 4) ≤ R) (hs : |s - R| ≤ S) :
    R / 2 + 2 ≤ s ∧ R / 2 + 1 < s := by
  have hS : 2 * S + 4 ≤ R := (le_max_right 64 (2 * S + 4)).trans hR
  have hs' := (abs_le.mp hs).1
  constructor <;> linarith

end JainFirst.Unconditional.ContinuationBreakingSlicedInverse.ExactCentralCutoffs
