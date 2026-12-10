module

public import JainFirst.Unconditional.ContinuationLimitUniqueness.Convergence

/-!
# Small changes of the original autonomous reading centre

The continuation sequence itself is unchanged.  Moving its autonomous
reading centre by an amount tending to zero preserves local uniform
convergence to the same fixed component.  This is the precise readback
needed when the separately constructed physical phase chooses its neck.
The central continuation component is never shifted.
-/

@[expose] public noncomputable section

open Filter Function Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationPreglueCloseness

open Floer ContinuationLimitUniqueness

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 2400000

local notation "Point" => (ℝ × ℝ)
local notation "Square" => (ChordInterval × ChordInterval)

variable {M : Type} [MetricSpace M]

/-- The original physical normalization controls the signed negative
centre without changing the selected neck sequence. -/
theorem negative_neck_error_of_abs_length_error
    (a R : ℕ → ℝ) (ha : Tendsto a atTop atBot)
    (hNormalized : Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0)) :
    Tendsto (fun n ↦ a n + R n) atTop (𝓝 0) := by
  refine hNormalized.congr' ?_
  filter_upwards [ha.eventually (eventually_le_atBot (0 : ℝ))] with n hn
  rw [abs_of_nonpos hn]
  ring

/-- The same original physical normalization controls the signed
positive centre, with precisely the upstream `R - |a|` error. -/
theorem positive_neck_error_of_abs_length_error
    (a R : ℕ → ℝ) (ha : Tendsto a atTop atTop)
    (hNormalized : Tendsto (fun n ↦ R n - |a n|) atTop (𝓝 0)) :
    Tendsto (fun n ↦ a n - R n) atTop (𝓝 0) := by
  have hNeg : Tendsto (fun n ↦ -(R n - |a n|)) atTop (𝓝 0) := by
    simpa only [neg_zero] using hNormalized.neg
  refine hNeg.congr' ?_
  filter_upwards [ha.eventually (eventually_ge_atTop (0 : ℝ))] with n hn
  rw [abs_of_nonneg hn]
  ring

/-- Compact readings are stable under a change of centre tending to zero.
The original compactified source maps and the full limiting map are kept. -/
theorem compactReading_of_centres_sub_tendsto_zero
    (w : ℕ → C(Square, M)) (u : C(Square, M)) (a b : ℕ → ℝ)
    (hRead : CompactReading w a u)
    (hba : Tendsto (fun n ↦ b n - a n) atTop (𝓝 0)) :
    CompactReading w b u := by
  intro K hK hKS
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn
    (show ContinuousOn (fun q : Point ↦ q.1) K from continuous_fst.continuousOn)
  let larger : Set Point := Icc (-B - 1) (B + 1) ×ˢ Icc (0 : ℝ) 1
  have hLarger : IsCompact larger := isCompact_Icc.prod isCompact_Icc
  have hLargerStrip : larger ⊆ closedStrip := fun _ h ↦ h.2
  have hWindow := hRead larger hLarger hLargerStrip
  have hSmall : ∀ᶠ n in atTop, |b n - a n| < 1 := by
    simpa only [Real.dist_eq, sub_zero] using
      (Metric.tendsto_nhds.1 hba 1 zero_lt_one)
  have hShift : Tendsto (fun n ↦ compactStripShift (b n - a n) u) atTop (𝓝 u) := by
    have h := continuous_compactStripShift.continuousAt.tendsto.comp
      (hba.prodMk_nhds (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ u) atTop (𝓝 u)))
    simpa only [Function.comp_def, compactStripShift_zero] using h
  apply Metric.tendstoUniformlyOn_iff.2
  intro ε hε
  filter_upwards [hSmall, Metric.tendstoUniformlyOn_iff.1 hWindow (ε / 2) (half_pos hε),
    Metric.tendsto_nhds.1 hShift (ε / 2) (half_pos hε)] with n hn hW hS z hz
  let z' : Point := z + (b n - a n, 0)
  have hBound : |z.1| ≤ B := by simpa only [Real.norm_eq_abs] using hB z hz
  have hz' : z' ∈ larger := by
    obtain ⟨hLeft, hRight⟩ := abs_le.1 hBound
    obtain ⟨hLower, hUpper⟩ := abs_lt.1 hn
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · change -B - 1 ≤ z.1 + (b n - a n)
      linarith
    · change z.1 + (b n - a n) ≤ B + 1
      linarith
    · have hzStrip := hKS hz
      change z.2 ∈ Icc (0 : ℝ) 1 at hzStrip
      simpa only [z', Prod.snd_add, add_zero] using hzStrip
  have hCalc : z' + (a n, 0) = z + (b n, 0) := by
    ext <;> simp only [z', Prod.fst_add, Prod.snd_add, add_zero] <;> ring
  have h₁ := hW z' hz'
  rw [hCalc] at h₁
  have h₂ := (ContinuousMap.dist_apply_le_dist
    (f := compactStripShift (b n - a n) u) (g := u)
    (stripParameter z.1, chordParameter z.2)).trans_lt hS
  have h₂' : dist (stripMap u z) (stripMap u z') < ε / 2 := by
    rw [dist_comm]
    simpa only [z', stripMap, compactStripShift_finite,
      Prod.fst_add, Prod.snd_add, add_zero] using h₂
  exact (dist_triangle (stripMap u z) (stripMap u z')
    (stripMap (w n) (z + (b n, 0)))).trans_lt (by linarith only [h₁, h₂'])

/-- A negative phase-normalized neck reads the same autonomous component
when its signed centre differs from the original centre by a vanishing amount. -/
theorem compactReading_negative_neck
    (w : ℕ → C(Square, M)) (u : C(Square, M)) (a R : ℕ → ℝ)
    (hRead : CompactReading w a u)
    (hNear : Tendsto (fun n ↦ a n + R n) atTop (𝓝 0)) :
    CompactReading w (fun n ↦ -R n) u := by
  apply compactReading_of_centres_sub_tendsto_zero w u a (fun n ↦ -R n) hRead
  have h := hNear.neg
  simpa only [neg_zero, neg_add_rev, sub_eq_add_neg] using h

/-- The corresponding positive phase-normalized neck keeps the same
autonomous component and the same original full endpoint paths. -/
theorem compactReading_positive_neck
    (w : ℕ → C(Square, M)) (u : C(Square, M)) (a R : ℕ → ℝ)
    (hRead : CompactReading w a u)
    (hNear : Tendsto (fun n ↦ a n - R n) atTop (𝓝 0)) :
    CompactReading w R u := by
  apply compactReading_of_centres_sub_tendsto_zero w u a R hRead
  have h := hNear.neg
  simpa only [neg_zero, neg_sub] using h

end JainFirst.Unconditional.ContinuationPreglueCloseness
