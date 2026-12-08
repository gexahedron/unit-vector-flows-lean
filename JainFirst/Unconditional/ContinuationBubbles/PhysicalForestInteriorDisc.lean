module

public import JainFirst.Unconditional.ContinuationBubbles.PhysicalForestClearance

/-! A sphere attaching in the interior of a disc has a genuine
whole-plane neck window at a fixed fraction of the outer width. This
is not the clearance-scale case of a sphere attaching on the real edge. -/

@[expose] public noncomputable section

open Bornology Complex Filter Metric Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false

/-- A relative ball below half the positive limiting height stays
strictly inside the literal strip on the given original sequence. -/
theorem native_interior_attachment_has_open_strip_ball
    {c d : ℕ → ℂ} {r : ℕ → ℝ} {S : Set ℂ} {z : ℂ} {top : Bool}
    (h : NativePhysicalChartShape d r S) (he : h.edge = some top)
    (hcoord : Tendsto (fun n ↦ (c n - d n) / (r n : ℂ)) atTop (𝓝 z))
    (hz : 0 < z.im) (hr0 : Tendsto r atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ w : ℂ, dist w (c n) ≤ (z.im / 2) * |r n| →
      0 < w.im ∧ w.im < 1 := by
  let a n := cylindricalSphereClearance top (c n)
  let R n := (z.im / 2) * |r n|
  have hA : Tendsto (fun n ↦ a n / |r n|) atTop (𝓝 z.im) :=
    native_signed_clearance_ratio_tendsto h he hcoord
  have hE : ∀ᶠ n in atTop, r n ≠ 0 := by
    filter_upwards [h.signedEdge top he] with n hn
    cases top
    · exact ne_of_gt hn
    · exact ne_of_lt hn
  have hA0 : Tendsto a atTop (𝓝 0) := by
    have hM := hA.mul hr0.abs
    rw [abs_zero,mul_zero] at hM
    refine hM.congr' ?_
    filter_upwards [hE] with n hn
    exact div_mul_cancel₀ _ (abs_pos.2 hn).ne'
  have hR0 : Tendsto R atTop (𝓝 0) := by
    simpa only [abs_zero,mul_zero] using hr0.abs.const_mul (z.im / 2)
  have ht : ∀ᶠ n in atTop, a n + R n < 1 := by
    have hSum := hA0.add hR0
    rw [add_zero] at hSum
    exact hSum.eventually (Iio_mem_nhds zero_lt_one)
  have hNear : ∀ᶠ n in atTop, R n < a n := by
    filter_upwards [hA.eventually (Ioi_mem_nhds (show z.im/2 < z.im by linarith)),hE] with n hn hR
    exact (lt_div_iff₀ (abs_pos.2 hR)).1 hn
  filter_upwards [ht,hNear] with n hFar hNear
  intro w hw
  have hd := (Complex.abs_im_le_norm (w - c n)).trans (by simpa only [dist_eq_norm] using hw)
  rw [Complex.sub_im] at hd
  have h₁ := (abs_le.1 hd).1
  have h₂ := (abs_le.1 hd).2
  change -R n ≤ w.im - (c n).im at h₁
  change w.im - (c n).im ≤ R n at h₂
  cases top
  · simp only [a,cylindricalSphereClearance,Bool.false_eq_true,ite_false] at hFar hNear
    exact ⟨by linarith only [hNear,h₁], by linarith only [hFar,h₂]⟩
  · simp only [a,cylindricalSphereClearance,ite_true] at hFar hNear
    exact ⟨by linarith only [hFar,h₁], by linarith only [hNear,h₂]⟩


/-- Every compact test at a true intermediate sphere scale lies in
the original open strip, even when the frozen attaching site is on
a physical edge. Real continuation shifts do not change this fence. -/
theorem native_interior_disc_intermediate_affine_inside
    {c d : ℕ → ℂ} {r b : ℕ → ℝ} {S : Set ℂ} {z : ℂ} {top : Bool}
    (h : NativePhysicalChartShape d r S) (he : h.edge = some top)
    (hcoord : Tendsto (fun n ↦ (c n - d n) / (r n : ℂ)) atTop (𝓝 z))
    (hz : 0 < z.im) (hr0 : Tendsto r atTop (𝓝 0))
    (hb : ∀ n, 0 < b n)
    (hSmall : Tendsto (fun n ↦ b n / |r n|) atTop (𝓝 0))
    (s : ℕ → ℝ) (T : Set ℂ) (hT : IsCompact T) :
    ∀ᶠ n in atTop, MapsTo (StableExtraction.planeRescale (c n - (s n : ℂ)) (b n)) T
      (Complex.im ⁻¹' Ioo (0 : ℝ) 1) := by
  obtain ⟨B,hB⟩ := isBounded_iff_forall_norm_le.1 hT.isBounded
  let C := max B 1
  have hevent : ∀ᶠ n in atTop, (b n / |r n|) * C < z.im / 2 := by
    have H := hSmall.mul_const C
    rw [zero_mul] at H
    exact H.eventually (Iio_mem_nhds (half_pos hz))
  have hNonzero : ∀ᶠ n in atTop, 0 < |r n| := by
    filter_upwards [h.signedEdge top he] with n hn
    cases top
    · exact abs_pos.2 (ne_of_gt hn)
    · exact abs_pos.2 (ne_of_lt hn)
  filter_upwards [hevent,hNonzero,native_interior_attachment_has_open_strip_ball h he hcoord hz hr0]
    with n hn hr hBall
  intro w hw
  have hbC : b n * C ≤ (z.im / 2) * |r n| := by
    apply ((div_lt_iff₀ hr).1 ?_).le
    simpa only [div_mul_eq_mul_div₀] using hn
  let q := c n + (b n : ℂ) * w
  have hDist : dist q (c n) ≤ (z.im / 2) * |r n| := by
    have hNorm : ‖w‖ ≤ C := (hB w hw).trans (le_max_left B 1)
    rw [dist_eq_norm,show q - c n = (b n : ℂ) * w by dsimp [q]; abel,
      norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos (hb n)]
    exact (mul_le_mul_of_nonneg_left hNorm (hb n).le).trans hbC
  have hEq : (StableExtraction.planeRescale (c n - (s n : ℂ)) (b n) w).im = q.im := by
    simp [StableExtraction.planeRescale,Complex.real_smul,q,Complex.add_im,Complex.sub_im]
  change (StableExtraction.planeRescale (c n - (s n : ℂ)) (b n) w).im ∈ Ioo (0 : ℝ) 1
  rw [hEq]
  exact hBall q hDist

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_interior_attachment_has_open_strip_ball' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_interior_attachment_has_open_strip_ball


/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_interior_disc_intermediate_affine_inside' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_interior_disc_intermediate_affine_inside
