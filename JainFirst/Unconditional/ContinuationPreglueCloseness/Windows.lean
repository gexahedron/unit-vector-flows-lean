module

public import JainFirst.Unconditional.ContinuationLimitUniqueness.Convergence

/-!
# From two retained component windows to the two whole exteriors

Local uniform convergence controls the bounded component windows.
The original complementary control and the continuous ends of those
components control everything outside the windows.  The estimates use
the original centres, with the transition window at their midpoint.
-/

@[expose] public noncomputable section

open Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationPreglueCloseness

open Floer ContinuationLimitUniqueness

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

section Metric

variable {X : Type*} [PseudoMetricSpace X]

/-- Compact component windows and the original three complementary
intervals control both entire exteriors and the full midpoint window.
The centres are arbitrary and their difference alone tends to infinity. -/
theorem twoLevel_comparison
    (p : ℕ → ℝ → X) (left right : ℝ → X) (a b : ℕ → ℝ)
    (out middle inp : X)
    (hGap : Tendsto (fun n ↦ b n - a n) atTop atTop)
    (hLeft : ∀ T : ℝ, TendstoUniformlyOn (fun n s ↦ p n (a n + s)) left
      atTop (Icc (-T) T))
    (hRight : ∀ T : ℝ, TendstoUniformlyOn (fun n s ↦ p n (b n + s)) right
      atTop (Icc (-T) T))
    (hOut : Tendsto left atBot (𝓝 out))
    (hLeftMiddle : Tendsto left atTop (𝓝 middle))
    (hRightMiddle : Tendsto right atBot (𝓝 middle))
    (hIn : Tendsto right atTop (𝓝 inp))
    (hControl : ∀ θ > (0 : ℝ), ∃ T₀ > (0 : ℝ), ∀ T ≥ T₀,
      ∀ᶠ n in atTop,
        (∀ s ≤ a n - T, dist (p n s) out < θ) ∧
        (∀ s ≥ b n + T, dist (p n s) inp < θ) ∧
        (∀ s ∈ Icc (a n + T) (b n - T), dist (p n s) middle < θ))
    (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ n in atTop,
      (∀ s ≤ (a n + b n) / 2 - 1, dist (p n s) (left (s - a n)) < ε) ∧
      (∀ s ≥ (a n + b n) / 2 + 1, dist (p n s) (right (s - b n)) < ε) ∧
      (∀ s : ℝ, |s - (a n + b n) / 2| ≤ 1 → dist (p n s) middle < ε) := by
  have hQuarter : 0 < ε / 4 := by positivity
  obtain ⟨A, hA⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hOut (ε / 4) hQuarter)
  obtain ⟨B, hB⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hLeftMiddle (ε / 4) hQuarter)
  obtain ⟨C, hC⟩ := eventually_atBot.1 (Metric.tendsto_nhds.1 hRightMiddle (ε / 4) hQuarter)
  obtain ⟨D, hD⟩ := eventually_atTop.1 (Metric.tendsto_nhds.1 hIn (ε / 4) hQuarter)
  obtain ⟨T₀, hT₀, hCtrl⟩ := hControl (ε / 4) hQuarter
  let T : ℝ := |T₀| + |A| + |B| + |C| + |D| + 1
  have hT : T₀ ≤ T := by
    dsimp [T]
    linarith [le_abs_self T₀, abs_nonneg A, abs_nonneg B, abs_nonneg C, abs_nonneg D]
  have hTA : -T ≤ A := by
    dsimp [T]
    linarith [neg_le_abs A, abs_nonneg T₀, abs_nonneg B, abs_nonneg C, abs_nonneg D]
  have hTB : B ≤ T := by
    dsimp [T]
    linarith [le_abs_self B, abs_nonneg T₀, abs_nonneg A, abs_nonneg C, abs_nonneg D]
  have hTC : -T ≤ C := by
    dsimp [T]
    linarith [neg_le_abs C, abs_nonneg T₀, abs_nonneg A, abs_nonneg B, abs_nonneg D]
  have hTD : D ≤ T := by
    dsimp [T]
    linarith [le_abs_self D, abs_nonneg T₀, abs_nonneg A, abs_nonneg B, abs_nonneg C]
  filter_upwards [hCtrl T hT,
    hGap.eventually (eventually_ge_atTop (2 * T + 2)),
    Metric.tendstoUniformlyOn_iff.1 (hLeft T) (ε / 4) hQuarter,
    Metric.tendstoUniformlyOn_iff.1 (hRight T) (ε / 4) hQuarter]
    with n hN hSep hL hR
  refine ⟨?_, ?_, ?_⟩
  · intro s hs
    by_cases hFar : s - a n ≤ -T
    · have hp := hN.1 s (by linarith)
      have hu := hA (s - a n) (hFar.trans hTA)
      have ht := dist_triangle (p n s) out (left (s - a n))
      rw [dist_comm out] at ht
      linarith
    · by_cases hMiddle : T ≤ s - a n
      · have hp := hN.2.2 s ⟨by linarith, by linarith⟩
        have hu := hB (s - a n) (hTB.trans hMiddle)
        have ht := dist_triangle (p n s) middle (left (s - a n))
        rw [dist_comm middle] at ht
        linarith
      · have hu := hL (s - a n) ⟨le_of_not_ge hFar, le_of_not_ge hMiddle⟩
        rw [show a n + (s - a n) = s by ring, dist_comm] at hu
        linarith
  · intro s hs
    by_cases hFar : T ≤ s - b n
    · have hp := hN.2.1 s (by linarith)
      have hu := hD (s - b n) (hTD.trans hFar)
      have ht := dist_triangle (p n s) inp (right (s - b n))
      rw [dist_comm inp] at ht
      linarith
    · by_cases hMiddle : s - b n ≤ -T
      · have hp := hN.2.2 s ⟨by linarith, by linarith⟩
        have hu := hC (s - b n) (hMiddle.trans hTC)
        have ht := dist_triangle (p n s) middle (right (s - b n))
        rw [dist_comm middle] at ht
        linarith
      · have hu := hR (s - b n) ⟨le_of_not_ge hMiddle, le_of_not_ge hFar⟩
        rw [show b n + (s - b n) = s by ring, dist_comm] at hu
        linarith
  · intro s hs
    obtain ⟨hLo, hHi⟩ := abs_le.mp hs
    have hp := hN.2.2 s ⟨by linarith, by linarith⟩
    linarith

end Metric

section Slices

variable {M : Type*} [MetricSpace M]
local notation "CI" => ChordInterval
local notation "Square" => (CI × CI)

/-- A compact reading controls every full transverse slice uniformly
on a compact longitudinal window, at the same original centre. -/
theorem compactReading_uniform_slices
    {w : ℕ → C(Square, M)} {a : ℕ → ℝ} {v : C(Square, M)}
    (h : CompactReading w a v) (T : ℝ) :
    TendstoUniformlyOn
      (fun n s ↦ (w n).curry (stripParameter (a n + s)))
      (fun s ↦ v.curry (stripParameter s)) atTop (Icc (-T) T) := by
  have hWindow := h (Icc (-T) T ×ˢ Icc (0 : ℝ) 1)
    (isCompact_Icc.prod isCompact_Icc) (fun _ hz ↦ hz.2)
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  filter_upwards [Metric.tendstoUniformlyOn_iff.1 hWindow (ε / 2) (half_pos hε)]
    with n hn s hs
  apply lt_of_le_of_lt ((ContinuousMap.dist_le (half_pos hε).le).2 ?_) (half_lt_self hε)
  intro t
  have ht := hn (s, (t : ℝ)) ⟨hs, t.property⟩
  simpa only [ContinuousMap.curry_apply, stripMap, Prod.fst_add, Prod.snd_add,
    add_zero, projIcc_of_mem zero_le_one t.property, add_comm] using ht.le

end Slices

end JainFirst.Unconditional.ContinuationPreglueCloseness
