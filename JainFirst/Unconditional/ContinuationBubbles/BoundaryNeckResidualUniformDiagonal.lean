module

public import JainFirst.Unconditional.ContinuationBubbles.CompactBubbleAttachmentResidualSubsequence


/-! Strict slow diagonal for the signed boundary neck. The selected
original positive area charge lies at genuine intermediate radii, and
the diagonal preserves the source patch information at each step. -/

@[expose] public noncomputable section

open Complex Filter Function MeasureTheory Metric Set TauCeti Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000

private theorem strict_boundary_subsequence_of_frequently_for_each
    {P : ℕ → ℕ → Prop} (hP : ∀ k, ∃ᶠ n in atTop, P k n) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∀ k, P k (σ k) := by
  choose m hgt h using fun k N ↦ frequently_atTop'.1 (hP k) N
  let σ : ℕ → ℕ := Nat.rec (m 0 0) (fun k n ↦ m (k+1) n)
  have hσ : StrictMono σ := strictMono_nat_of_lt_succ fun k ↦ hgt (k+1) (σ k)
  exact ⟨σ,hσ,fun k ↦ Nat.rec (h 0 0) (fun k _ ↦ h (k+1) (σ k)) k⟩

/-- If arbitrary deeper fixed cuts carry the same positive original
mass infinitely often, one strict subsequence produces a genuine
middle width d, with inner/d→0 and d/outer→0. -/
theorem exists_strict_diagonal_intermediate_boundary_neck_probe_with_radius_bounds
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {c₀ : ℂ} (hc : Tendsto c atTop (𝓝 c₀))
    {b₀ : ℝ} (hb₀ : 0 < b₀) {f : ℕ → ℂ → ℝ} {δ : ℝ}
    {a : ℕ → ℝ} (ha : ∀ n : ℕ, (n:ℝ)+1 ≤ a n)
    {R : ℕ → ℕ → Prop}
    (hRetain : ∀ k, ∀ᶠ n in atTop, R k n)
    (hCharge : ∀ k : ℕ, ∃ᶠ n in atTop,
      ∃ z ∈ boundaryNeckHalfAnnulus (c n) (a k*ε n) (b₀*ρ n/a k),
        δ ≤ ∫ w in boundaryNeckProbe (c n) z, f n w) :
    ∃ (σ : ℕ → ℕ) (z : ℕ → ℂ), StrictMono σ ∧ Tendsto z atTop (𝓝 c₀) ∧
      let d (n : ℕ) := ‖z n-c (σ n)‖
      (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ε (σ n)/d n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ d n/ρ (σ n)) atTop (𝓝 0) ∧
      ∀ n, R n (σ n) ∧ z n ∈ boundaryHalfPlane ∧
        a n * ε (σ n) ≤ d n ∧ d n ≤ b₀*ρ (σ n)/a n ∧
        δ ≤ ∫ w in boundaryNeckProbe (c (σ n)) (z n), f (σ n) w := by
  have hCh (k : ℕ) : ∃ᶠ n in atTop,
      ∃ z ∈ boundaryNeckHalfAnnulus (c n) (a k*ε n) (b₀*ρ n/a k),
        R k n ∧ δ ≤ ∫ w in boundaryNeckProbe (c n) z,f n w := by
    refine ((hCharge k).and_eventually (hRetain k)).mono ?_
    rintro n ⟨⟨z,hz,hm⟩,hR⟩
    exact ⟨z,hz,hR,hm⟩
  obtain ⟨σ,hσ,hData⟩ := strict_boundary_subsequence_of_frequently_for_each hCh
  choose z hz hmass using hData
  let d (n : ℕ) := ‖z n-c (σ n)‖
  have hn (n : ℕ) : 0 < (n:ℝ)+1 := by positivity
  have ha₀ (n : ℕ) : 0 < a n := (hn n).trans_le (ha n)
  have hd (n : ℕ) : 0 < d n := (mul_pos (ha₀ n) (hε _)).trans_le (hz n).2.1
  have hI (n : ℕ) : ε (σ n)/d n ≤ 1/((n:ℝ)+1) := by
    refine (div_le_div_iff₀ (hd n) (hn n)).2 ?_
    have h := (mul_le_mul_of_nonneg_right (ha n) (hε (σ n)).le).trans (hz n).2.1
    nlinarith only [h]
  have hO (n : ℕ) : d n/ρ (σ n) ≤ b₀/((n:ℝ)+1) := by
    refine (div_le_div_iff₀ (hρ _) (hn n)).2 ?_
    have hcut : b₀*ρ (σ n)/a n ≤ b₀*ρ (σ n)/((n:ℝ)+1) :=
      div_le_div_of_nonneg_left (mul_nonneg hb₀.le (hρ _).le) (hn n) (ha n)
    have h := (le_div_iff₀ (hn n)).1 ((hz n).2.2.trans hcut)
    nlinarith only [h]
  have hN : Tendsto (fun n : ℕ ↦ (n:ℝ)+1) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ le_add_of_nonneg_right zero_le_one) tendsto_natCast_atTop_atTop
  have hInv : Tendsto (fun n : ℕ ↦ 1/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [one_div,Function.comp_def] using tendsto_inv_atTop_zero.comp hN
  have hInvB : Tendsto (fun n : ℕ ↦ b₀/((n:ℝ)+1)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, one_mul,mul_zero] using hInv.const_mul b₀
  have hIL := squeeze_zero (fun n ↦ div_nonneg (hε _).le (hd n).le) hI hInv
  have hOL := squeeze_zero (fun n ↦ div_nonneg (hd n).le (hρ _).le) hO hInvB
  have hd0 : Tendsto d atTop (𝓝 0) := by
    have h := hOL.mul (hρ₀.comp hσ.tendsto_atTop)
    apply (show Tendsto (fun n ↦ (d n/ρ (σ n))*ρ (σ n)) atTop (𝓝 0) by
      simpa only [zero_mul,Function.comp_def] using h).congr
    intro n
    exact div_mul_cancel₀ _ (hρ _).ne'
  have hZ : Tendsto z atTop (𝓝 c₀) := by
    rw [Metric.tendsto_nhds]
    intro r hr
    filter_upwards [hd0.eventually (gt_mem_nhds (half_pos hr)),
      (hc.comp hσ.tendsto_atTop).eventually (ball_mem_nhds c₀ (half_pos hr))] with n hn hn'
    change d n < r/2 at hn
    change dist (c (σ n)) c₀ < r/2 at hn'
    have hTri := dist_triangle (z n) (c (σ n)) c₀
    rw [show dist (z n) (c (σ n)) = d n by simp [d,dist_eq_norm]] at hTri
    linarith
  exact ⟨σ,z,hσ,hZ,hd,hd0,hIL,hOL,fun n ↦ ⟨(hmass n).1,(hz n).1,(hz n).2.1,(hz n).2.2,(hmass n).2⟩⟩

/-- Original linear-cut specialization. -/
theorem exists_strict_diagonal_intermediate_boundary_neck_probe
    {c : ℕ → ℂ} {ε ρ : ℕ → ℝ} (hε : ∀ n, 0 < ε n) (hρ : ∀ n, 0 < ρ n)
    (hρ₀ : Tendsto ρ atTop (𝓝 0)) {c₀ : ℂ} (hc : Tendsto c atTop (𝓝 c₀))
    {b₀ : ℝ} (hb₀ : 0 < b₀) {f : ℕ → ℂ → ℝ} {δ : ℝ}
    {R : ℕ → ℕ → Prop}
    (hRetain : ∀ k, ∀ᶠ n in atTop, R k n)
    (hCharge : ∀ k : ℕ, ∃ᶠ n in atTop,
      ∃ z ∈ boundaryNeckHalfAnnulus (c n) (((k : ℝ)+1)*ε n) (b₀*ρ n/((k : ℝ)+1)),
        δ ≤ ∫ w in boundaryNeckProbe (c n) z, f n w) :
    ∃ (σ : ℕ → ℕ) (z : ℕ → ℂ), StrictMono σ ∧ Tendsto z atTop (𝓝 c₀) ∧
      let d (n : ℕ) := ‖z n-c (σ n)‖
      (∀ n, 0 < d n) ∧ Tendsto d atTop (𝓝 0) ∧
      Tendsto (fun n ↦ ε (σ n)/d n) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ d n/ρ (σ n)) atTop (𝓝 0) ∧
      ∀ n, R n (σ n) ∧ z n ∈ boundaryHalfPlane ∧ δ ≤ ∫ w in boundaryNeckProbe (c (σ n)) (z n), f (σ n) w := by
  obtain ⟨σ,z,hσ,hz,hd,hd₀,hI,hO,hR⟩ :=
    exists_strict_diagonal_intermediate_boundary_neck_probe_with_radius_bounds hε hρ hρ₀ hc hb₀
      (a := fun n ↦ (n:ℝ)+1) (fun _ ↦ le_rfl) hRetain hCharge
  exact ⟨σ,z,hσ,hz,hd,hd₀,hI,hO,fun n ↦ ⟨(hR n).1,(hR n).2.1,(hR n).2.2.2.2⟩⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_strict_diagonal_intermediate_boundary_neck_probe' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_strict_diagonal_intermediate_boundary_neck_probe

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_strict_diagonal_intermediate_boundary_neck_probe_with_radius_bounds' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_strict_diagonal_intermediate_boundary_neck_probe_with_radius_bounds
