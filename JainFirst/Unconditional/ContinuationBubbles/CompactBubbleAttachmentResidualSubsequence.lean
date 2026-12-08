module

public import JainFirst.Unconditional.ContinuationBubbles.BoundaryNeckAttachmentShell
public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckResidualSubsequence

/-! The horizontal area in a shrinking signed boundary probe cannot pay
for a positive original mass. This elementary selection does not assert
that the probe is separated from any known chart. -/

@[expose] public noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- The signed half-ball probe supplied by the boundary residual estimate. -/
def boundaryNeckProbe (c z : ℂ) : Set ℂ :=
  boundaryHalfPlane ∩ closedBall z (‖z-c‖/2)

theorem boundaryNeckProbe_subset_wide {c z : ℂ} {a b : ℝ}
    (hz : z ∈ boundaryNeckHalfAnnulus c a b) :
    boundaryNeckProbe c z ⊆ boundaryNeckHalfAnnulus c (a/2) (2*b) := by
  intro q hq
  have hqz : ‖q-z‖ ≤ ‖z-c‖/2 := by
    simpa only [mem_closedBall,dist_eq_norm] using hq.2
  have hlo := norm_sub_le_norm_sub_add_norm_sub z q c
  have hhi := norm_sub_le_norm_sub_add_norm_sub q z c
  rw [norm_sub_rev z q] at hlo
  exact ⟨hq.1,by linarith [hz.2.1],by linarith [hz.2.2]⟩

theorem interiorNeckProbe_subset_wide {c z : ℂ} {a b : ℝ}
    (hz : z ∈ interiorNeckAnnulus c a b) :
    ball z (‖z-c‖/4) ⊆ interiorNeckAnnulus c (a/2) (2*b) := by
  intro q hq
  have hqz : ‖q-z‖ < ‖z-c‖/4 := by
    simpa only [mem_ball,dist_eq_norm] using hq
  have hlo := norm_sub_le_norm_sub_add_norm_sub z q c
  have hhi := norm_sub_le_norm_sub_add_norm_sub q z c
  rw [norm_sub_rev z q] at hlo
  exact ⟨by linarith [hz.1,norm_nonneg (z-c)],by linarith [hz.2,norm_nonneg (z-c)]⟩

theorem eventually_boundary_neck_probe_source_area_lt
    {c : ℕ → ℂ} {a b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ z ∈ boundaryNeckHalfAnnulus (c n) (a n) (b n),
      volume.real (boundaryNeckProbe (c n) z) < δ := by
  have hzero : Tendsto (fun n ↦ (b n/2)^2 * Real.pi) atTop (𝓝 0) := by
    simpa only [zero_div,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] using
      ((hb.div_const 2).pow 2).mul_const Real.pi
  filter_upwards [hzero.eventually (gt_mem_nhds hδ)] with n hn z hz
  have hr : 0 ≤ ‖z-c n‖/2 := by positivity
  have hB : volume.real (closedBall z (‖z-c n‖/2)) = (‖z-c n‖/2)^2 * Real.pi := by
    rw [measureReal_def,Complex.volume_closedBall,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr]
    simp
  refine (measureReal_mono (show boundaryNeckProbe (c n) z ⊆ closedBall z (‖z-c n‖/2)
    from inter_subset_right) measure_closedBall_lt_top.ne).trans_lt ?_
  rw [hB]
  refine lt_of_le_of_lt ?_ hn
  have hle := hz.2.2
  gcongr

/-- The strict subsequence contains actual positively charged half-balls.
The additional predicate `W` keeps any chosen eventual geometric
containment on every selected term, rather than just eventually. -/
theorem exists_native_boundary_neck_charge_subsequence
    {c : ℕ → ℂ} {a b : ℕ → ℝ} {f : ℕ → ℂ → ℝ} {P W : ℕ → Prop}
    (hb : Tendsto b atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ)
    (hWide : ∀ᶠ n in atTop, W n)
    (hAlt : ∀ᶠ n in atTop, P n ∨
      ∃ z ∈ boundaryNeckHalfAnnulus (c n) (a n) (b n),
        δ ≤ volume.real (boundaryNeckProbe (c n) z) +
          (∫ w in boundaryNeckProbe (c n) z, f n w))
    (hLarge : ¬∀ᶠ n in atTop, P n) :
    ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∃ z : ℕ → ℂ,
      ∀ n, W (τ n) ∧ z n ∈ boundaryNeckHalfAnnulus (c (τ n)) (a (τ n)) (b (τ n)) ∧
        δ/2 ≤ ∫ w in boundaryNeckProbe (c (τ n)) (z n), f (τ n) w := by
  classical
  have hV := eventually_boundary_neck_probe_source_area_lt (c := c) (a := a) hb (half_pos hδ)
  have hF : ∃ᶠ n in atTop, ∃ z, W n ∧ z ∈ boundaryNeckHalfAnnulus (c n) (a n) (b n) ∧
      δ/2 ≤ ∫ w in boundaryNeckProbe (c n) z, f n w := by
    refine ((not_eventually.mp hLarge).and_eventually (hWide.and (hAlt.and hV))).mono ?_
    intro n hn
    obtain ⟨hP,hW,hAlt',hV'⟩ := hn
    rcases hAlt' with h|⟨z,hz,hmass⟩
    · exact (hP h).elim
    · exact ⟨z,hW,hz,by linarith [hV' z hz]⟩
  obtain ⟨τ,hτ,hUse⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp hF)
  choose z hz using hUse
  exact ⟨τ,hτ,z,hz⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.boundaryNeckProbe_subset_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.boundaryNeckProbe_subset_wide

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.interiorNeckProbe_subset_wide' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.interiorNeckProbe_subset_wide

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.eventually_boundary_neck_probe_source_area_lt' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.eventually_boundary_neck_probe_source_area_lt

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_boundary_neck_charge_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_boundary_neck_charge_subsequence
