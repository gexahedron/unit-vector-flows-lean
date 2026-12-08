module

public import JainFirst.Unconditional.ContinuationBubbles.InteriorNeckAttachmentEstimate
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls

/-! In the rescaling limit the shrinking horizontal area cannot pay
for the positive local charge. Persistent large residuals therefore give
an actual strict subsequence with positive original native mass. -/

@[expose] public noncomputable section

open Complex Filter MeasureTheory Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- On shrinking interior annuli, the genuine geometric source-volume term
vanishes uniformly in every possible charged ball centre. -/
theorem eventually_neck_ball_source_area_lt
    {c : ℕ → ℂ} {a b : ℕ → ℝ} (hb : Tendsto b atTop (𝓝 0))
    {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ n in atTop, ∀ z ∈ interiorNeckAnnulus (c n) (a n) (b n),
      volume.real (ball z (‖z-c n‖/4)) < δ := by
  have hzero : Tendsto (fun n ↦ (b n/4)^2 * Real.pi) atTop (𝓝 0) := by
    simpa only [zero_div,zero_pow (by decide : (2:ℕ) ≠ 0),zero_mul] using
      ((hb.div_const 4).pow 2).mul_const Real.pi
  filter_upwards [hzero.eventually (gt_mem_nhds hδ)] with n hn z hz
  have hr : 0 ≤ ‖z-c n‖/4 := by positivity
  have hB : volume.real (ball z (‖z-c n‖/4)) = (‖z-c n‖/4)^2 * Real.pi := by
    rw [measureReal_def,Complex.volume_ball,ENNReal.toReal_mul,ENNReal.toReal_pow,
      ENNReal.toReal_ofReal hr]
    simp
  rw [hB]
  refine lt_of_le_of_lt ?_ hn
  have hle := hz.2
  gcongr

/-- When a residual-neck small-area alternative fails to hold eventually,
one common strict subsequence has actual positively charged native windows.
The lower bound cannot be supplied merely by the graph's shrinking base. -/
theorem exists_native_interior_neck_charge_subsequence
    {c : ℕ → ℂ} {a b : ℕ → ℝ} {f : ℕ → ℂ → ℝ} {P : ℕ → Prop}
    (hb : Tendsto b atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ)
    (hAlt : ∀ᶠ n in atTop, P n ∨
      ∃ z ∈ interiorNeckAnnulus (c n) (a n) (b n),
        δ ≤ volume.real (ball z (‖z-c n‖/4)) + (∫ w in ball z (‖z-c n‖/4), f n w))
    (hLarge : ¬∀ᶠ n in atTop, P n) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧ ∃ z : ℕ → ℂ,
      ∀ n, z n ∈ interiorNeckAnnulus (c (σ n)) (a (σ n)) (b (σ n)) ∧
        δ/2 ≤ ∫ w in ball (z n) (‖z n-c (σ n)‖/4), f (σ n) w := by
  classical
  have hV := eventually_neck_ball_source_area_lt (c := c) (a := a) hb (half_pos hδ)
  have hF : ∃ᶠ n in atTop, ∃ z ∈ interiorNeckAnnulus (c n) (a n) (b n),
      δ/2 ≤ ∫ w in ball z (‖z-c n‖/4), f n w := by
    refine ((not_eventually.mp hLarge).and_eventually (hAlt.and hV)).mono ?_
    intro n hn
    obtain ⟨hP,hAlt',hV'⟩ := hn
    rcases hAlt' with h|⟨z,hz,hmass⟩
    · exact (hP h).elim
    · exact ⟨z,hz,by linarith [hV' z hz]⟩
  obtain ⟨σ,hσ,hUse⟩ := Nat.exists_strictMono_subsequence (frequently_atTop'.mp hF)
  choose z hz hzM using hUse
  exact ⟨σ,hσ,z,fun n ↦ ⟨hz n,hzM n⟩⟩

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.exists_native_interior_neck_charge_subsequence' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.exists_native_interior_neck_charge_subsequence
