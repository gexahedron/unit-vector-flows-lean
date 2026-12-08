module

public import JainFirst.Unconditional.ContinuationBubbles.FootprintSeparation
import all JainFirst.Unconditional.ContinuationBubbles.FootprintSeparation

/-! Radial envelopes of actual fixed signed old footprints.
The separation assumptions distinguish adjacent bands; an additional
intermediate occupied scale is not silently omitted. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

/-- Old chart centres and widths both bounded at the inner scale can
only contribute inside one fixed multiple of that scale on each bounded
old trim. -/
theorem native_old_neck_footprint_inner_envelope
    {a c : ℕ → ℂ} {r ε : ℕ → ℝ} {T : Set ℂ} (hT : Bornology.IsBounded T)
    {A R : ℝ} (_hε : ∀ n, 0 ≤ ε n)
    (ha : ∀ᶠ n in atTop, ‖a n-c n‖ ≤ A*ε n)
    (hr : ∀ᶠ n in atTop, |r n| ≤ R*ε n) :
    ∃ α : ℝ, ∀ᶠ n in atTop, ∀ z ∈ affineFootprint (a n) (r n) T, ‖z-c n‖ ≤ α*ε n := by
  obtain ⟨B,hB⟩ := hT.subset_closedBall (0 : ℂ)
  refine ⟨A+R*max B 0,?_⟩
  filter_upwards [ha,hr] with n han hrn z hz
  obtain ⟨x,hx,rfl⟩ := hz
  have hxB : ‖x‖ ≤ max B 0 := (mem_closedBall_zero_iff.1 (hB hx)).trans (le_max_left _ _)
  have hAmp : ‖(r n : ℂ)*x‖ ≤ R*ε n*max B 0 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left hxB (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_right hrn (le_max_right _ _))
  change ‖a n+(r n : ℂ)*x-c n‖ ≤ (A+R*max B 0)*ε n
  have hN := norm_add_le (a n-c n) ((r n : ℂ)*x)
  rw [show a n-c n+(r n : ℂ)*x = a n+(r n : ℂ)*x-c n by ring] at hN
  linarith

/-- The trimmed footprint of a true outer ancestor stays a fixed outer
distance away from the child centre. The removed point is the actual
ancestor-coordinate attachment, and its scale must dominate a
positive multiple of the declared outer neck scale. -/
theorem native_old_ancestor_footprint_outer_envelope
    {a c : ℕ → ℂ} {r ρ : ℕ → ℝ} {T : Set ℂ} {q : ℂ}
    {δ γ : ℝ} (hδ : 0 < δ) (_hγ : 0 < γ)
    (hr : ∀ n, r n ≠ 0)
    (hq : Tendsto (fun n ↦ (c n-a n)/(r n : ℂ)) atTop (𝓝 q))
    (hT : Disjoint T (ball q δ))
    (hWidth : ∀ᶠ n in atTop, γ*ρ n ≤ |r n|) :
    ∀ᶠ n in atTop, ∀ z ∈ affineFootprint (a n) (r n) T,
      (δ*γ/2)*ρ n ≤ ‖z-c n‖ := by
  have hNear := hq.eventually (ball_mem_nhds q (half_pos hδ))
  filter_upwards [hWidth,hNear] with n hn hqn z hz
  obtain ⟨x,hx,rfl⟩ := hz
  have hxq : δ ≤ ‖x-q‖ := by
    apply le_of_not_gt
    intro h
    exact Set.disjoint_left.1 hT hx (mem_ball.2 (by simpa only [dist_eq_norm] using h))
  have hqNear : ‖(c n-a n)/(r n : ℂ)-q‖ < δ/2 := by
    simpa only [mem_ball,dist_eq_norm] using hqn
  have hTri := norm_sub_le_norm_sub_add_norm_sub x ((c n-a n)/(r n : ℂ)) q
  have hSep : δ/2 ≤ ‖x-(c n-a n)/(r n : ℂ)‖ := by linarith
  have hrC : (r n : ℂ) ≠ 0 := by exact_mod_cast hr n
  have hAff :
      a n + (r n : ℂ)*x - c n = (r n : ℂ)*(x-(c n-a n)/(r n : ℂ)) := by
    field_simp
    ring
  change (δ*γ/2)*ρ n ≤ ‖a n+(r n : ℂ)*x-c n‖
  rw [hAff,norm_mul,Complex.norm_real,Real.norm_eq_abs]
  calc
    (δ*γ/2)*ρ n = (δ/2)*(γ*ρ n) := by ring
    _ ≤ (δ/2)*|r n| := mul_le_mul_of_nonneg_left hn (half_pos hδ).le
    _ ≤ |r n| *‖x-(c n-a n)/(r n : ℂ)‖ := by
      rw [mul_comm (δ/2)]
      exact mul_le_mul_of_nonneg_left hSep (abs_nonneg _)

/-- A genuinely distant old footprint remains outside a fixed multiple
of the actual outer scale if its own width is negligible relative to
the centre distance. -/
theorem native_old_distant_footprint_outer_envelope
    {a c : ℕ → ℂ} {r ρ : ℕ → ℝ} {T : Set ℂ} (hT : Bornology.IsBounded T)
    {γ : ℝ} (_hγ : 0 < γ)
    (hDist : ∀ᶠ n in atTop, 0 < ‖a n-c n‖)
    (hOuter : ∀ᶠ n in atTop, γ*ρ n ≤ ‖a n-c n‖)
    (hSmall : Tendsto (fun n ↦ |r n| / ‖a n-c n‖) atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ z ∈ affineFootprint (a n) (r n) T,
      (γ/2)*ρ n ≤ ‖z-c n‖ := by
  obtain ⟨B,hB⟩ := hT.subset_closedBall (0 : ℂ)
  let C := max B 0 + 1
  have hC : 0 < C := by dsimp [C]; linarith [le_max_right B 0]
  have hCN : ∀ x ∈ T, ‖x‖ ≤ C := fun x hx ↦ (mem_closedBall_zero_iff.1 (hB hx)).trans
    ((le_max_left _ _).trans (by dsimp [C]; linarith))
  have hClose := hSmall.eventually (Iio_mem_nhds (show 0 < 1/(2*C) by positivity))
  filter_upwards [hDist,hOuter,hClose] with n hd ho hn z hz
  obtain ⟨x,hx,rfl⟩ := hz
  have hScale : |r n| *C < ‖a n-c n‖/2 := by
    change |r n|/‖a n-c n‖ < 1/(2*C) at hn
    have ht := (div_lt_iff₀ hd).1 hn
    have hS := mul_lt_mul_of_pos_right ht hC
    rw [show 1/(2*C)*‖a n-c n‖*C = ‖a n-c n‖/2 by field_simp] at hS
    exact hS
  have hSmall' : ‖(r n : ℂ)*x‖ < ‖a n-c n‖/2 := by
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs]
    exact (mul_le_mul_of_nonneg_left (hCN x hx) (abs_nonneg _)).trans_lt hScale
  have hN := norm_sub_le ((a n-c n)+(r n : ℂ)*x) ((r n : ℂ)*x)
  rw [add_sub_cancel_right, show a n-c n+(r n : ℂ)*x = a n+(r n : ℂ)*x-c n by ring] at hN
  change (γ/2)*ρ n ≤ ‖a n+(r n : ℂ)*x-c n‖
  linarith

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_old_neck_footprint_inner_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_old_neck_footprint_inner_envelope

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_old_ancestor_footprint_outer_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_old_ancestor_footprint_outer_envelope

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.native_old_distant_footprint_outer_envelope' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.native_old_distant_footprint_outer_envelope
