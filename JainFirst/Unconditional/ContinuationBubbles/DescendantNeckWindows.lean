module

public import JainFirst.Unconditional.ContinuationBubbles.DescendantWindowsPlane
public import JainFirst.Unconditional.ContinuationBubbles.TreeFootprintBudget

/-! A localized concentration between two existing scales has an
unambiguous original-source incidence. A chart smaller than its distance
from an inner anchor is a separated sibling in the appropriate ancestor,
or is distant from that ancestor too. A diffuse annulus is not a seed. -/

@[expose] public noncomputable section

open Complex Filter Function Metric Set Topology
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBubbles

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4100000

/-- Perturbing both physical anchors by little-oh of their measured
distance preserves that distance asymptotically, even while it shrinks. -/
theorem neck_normalized_distance_tendsto_one
    {x y c b : ℕ → ℂ} (hd : ∀ n, 0 < dist (x n) (y n))
    (hc : Tendsto (fun n ↦ dist (c n) (x n) / dist (x n) (y n)) atTop (𝓝 0))
    (hb : Tendsto (fun n ↦ dist (b n) (y n) / dist (x n) (y n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ dist (c n) (b n) / dist (x n) (y n)) atTop (𝓝 1) := by
  rw [tendsto_iff_dist_tendsto_zero]
  have hsum := hc.add hb
  rw [zero_add] at hsum
  refine squeeze_zero (fun _ ↦ dist_nonneg) (fun n ↦ ?_) hsum
  rw [Real.dist_eq, ← div_self (hd n).ne', ← sub_div, abs_div,
    abs_of_pos (hd n), ← add_div]
  exact div_le_div_of_nonneg_right (dist_dist_dist_le _ _ _ _) (hd n).le

/-- With two actual chart widths little-oh of the neck distance, the
ratio to the larger width diverges as required by physical packing. -/
theorem neck_charts_distant_at_larger_scale
    {c b : ℕ → ℂ} {d r s : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hs : ∀ n, s n ≠ 0)
    (hDist : Tendsto (fun n ↦ dist (c n) (b n) / d n) atTop (𝓝 1))
    (hr : Tendsto (fun n ↦ |r n| / d n) atTop (𝓝 0))
    (hs₀ : Tendsto (fun n ↦ |s n| / d n) atTop (𝓝 0)) :
    Tendsto (fun n ↦ dist (c n) (b n) / max |r n| |s n|) atTop atTop := by
  have hmax : Tendsto (fun n ↦ max |r n| |s n| / d n) atTop (𝓝 0) := by
    have h := hr.max hs₀
    simp only [max_div_div_right (hd _).le,max_self] at h
    exact h
  refine tendsto_atTop.2 fun A ↦ ?_
  let B := max A 0 + 1
  have hB : 0 < B := add_pos_of_nonneg_of_pos (le_max_right _ _) one_pos
  have hAB : A ≤ B := (le_max_left _ _).trans (le_add_of_nonneg_right zero_le_one)
  have hb : 0 < 1 / (2*B) := by positivity
  filter_upwards [hDist.eventually (lt_mem_nhds (by norm_num : (1 : ℝ)/2 < 1)),
    hmax.eventually (gt_mem_nhds hb)] with n hD hW
  have hWpos : 0 < max |r n| |s n| := (abs_pos.2 (hs n)).trans_le (le_max_right _ _)
  apply (le_div_iff₀ hWpos).2
  have h₁ := (lt_div_iff₀ (hd n)).1 hD
  have h₂ := (div_lt_iff₀ (hd n)).1 hW
  calc
    A * max |r n| |s n| ≤ B * max |r n| |s n| := mul_le_mul_of_nonneg_right hAB hWpos.le
    _ ≤ B * ((1/(2*B))*d n) := mul_le_mul_of_nonneg_left h₂.le hB.le
    _ = (1/2 : ℝ)*d n := by field_simp
    _ ≤ dist (c n) (b n) := h₁.le

/-- A normalized neck child at infinity of the inner chart is physically
separate from that chart; a small relative displacement of its actual
signed anchor cannot spoil this separation. -/
theorem neck_child_separated_from_inner
    {x b c : ℕ → ℂ} {s ε : ℕ → ℝ}
    (hd : ∀ n, 0 < dist (x n) (b n)) (hε : ∀ n, ε n ≠ 0)
    (hc : Tendsto (fun n ↦ dist (c n) (x n) / dist (x n) (b n)) atTop (𝓝 0))
    (hInner : Tendsto (fun n ↦ |s n| / dist (x n) (b n)) atTop (𝓝 0))
    (hNew : Tendsto (fun n ↦ |ε n| / dist (x n) (b n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ dist (c n) (b n) / max |s n| |ε n|) atTop atTop :=
  neck_charts_distant_at_larger_scale hd hε
    (neck_normalized_distance_tendsto_one hd hc (by
      simpa only [dist_self,zero_div] using (tendsto_const_nhds : Tendsto (fun _ : ℕ ↦ (0 : ℝ)) atTop (𝓝 0))))
    hInner hNew

/-- At intermediate scales, the new chart attaches at the already
recorded finite ancestor coordinate. Its scale relative to the ancestor
uses the actual sign of both physical affine coordinates. -/
theorem neck_child_same_finite_ancestor_attachment
    {a b x c : ℕ → ℂ} {r ε : ℕ → ℝ}
    (hr : ∀ n, r n ≠ 0) (hd : ∀ n, 0 < dist (x n) (b n)) {p : ℂ}
    (hAncestor : Tendsto (fun n ↦ (b n-a n)/(r n : ℂ)) atTop (𝓝 p))
    (hc : Tendsto (fun n ↦ dist (c n) (x n) / dist (x n) (b n)) atTop (𝓝 0))
    (hDepth : Tendsto (fun n ↦ dist (x n) (b n) / |r n|) atTop (𝓝 0))
    (hNew : Tendsto (fun n ↦ |ε n| / dist (x n) (b n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (c n-a n)/(r n : ℂ)) atTop (𝓝 p) ∧
    Tendsto (fun n ↦ ε n/r n) atTop (𝓝 0) := by
  have hx : Tendsto (fun n ↦ (x n-b n)/(r n : ℂ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    exact hDepth.congr fun n ↦ by rw [norm_div,norm_real,Real.norm_eq_abs,dist_eq_norm]
  have hcx : Tendsto (fun n ↦ (c n-x n)/(r n : ℂ)) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.2
    have h := hc.mul hDepth
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    rw [norm_div,norm_real,Real.norm_eq_abs,← dist_eq_norm]
    field_simp [(hd n).ne',abs_ne_zero.2 (hr n)]
  refine ⟨?_,?_⟩
  · have hs := (hcx.add hx).add hAncestor
    rw [zero_add,zero_add] at hs
    refine hs.congr fun n ↦ ?_
    rw [← add_div,← add_div]
    congr 1
    ring
  · apply tendsto_zero_iff_norm_tendsto_zero.2
    have h := hNew.mul hDepth
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    rw [Real.norm_eq_abs,abs_div]
    field_simp [(hd n).ne',abs_ne_zero.2 (hr n)]

/-- A concentrated localized chart outside the scale of this ancestor
is separate from the ancestor too, provided the old inner chart was
genuinely at a finite ancestor coordinate. One may then check a larger
ancestor without ever assigning the chart to infinity here. -/
theorem neck_child_separated_from_finite_ancestor
    {a b x c : ℕ → ℂ} {r ε : ℕ → ℝ}
    (hr : ∀ n, r n ≠ 0) (hε : ∀ n, ε n ≠ 0) (hd : ∀ n, 0 < dist (x n) (b n)) {p : ℂ}
    (hAncestor : Tendsto (fun n ↦ (b n-a n)/(r n : ℂ)) atTop (𝓝 p))
    (hc : Tendsto (fun n ↦ dist (c n) (x n) / dist (x n) (b n)) atTop (𝓝 0))
    (hOut : Tendsto (fun n ↦ |r n| / dist (x n) (b n)) atTop (𝓝 0))
    (hNew : Tendsto (fun n ↦ |ε n| / dist (x n) (b n)) atTop (𝓝 0)) :
    Tendsto (fun n ↦ dist (c n) (a n) / max |r n| |ε n|) atTop atTop := by
  have hA : Tendsto (fun n ↦ dist (a n) (b n) / dist (x n) (b n)) atTop (𝓝 0) := by
    have h := hAncestor.norm.mul hOut
    rw [mul_zero] at h
    refine h.congr fun n ↦ ?_
    rw [norm_div,norm_real,Real.norm_eq_abs,← dist_eq_norm,dist_comm (b n) (a n)]
    field_simp [abs_ne_zero.2 (hr n),(hd n).ne']
  exact neck_charts_distant_at_larger_scale hd hε
    (neck_normalized_distance_tendsto_one hd hc hA) hOut hNew

end JainFirst.Unconditional.ContinuationBubbles

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.neck_normalized_distance_tendsto_one' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.neck_normalized_distance_tendsto_one

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.neck_charts_distant_at_larger_scale' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.neck_charts_distant_at_larger_scale

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.neck_child_separated_from_inner' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.neck_child_separated_from_inner

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.neck_child_same_finite_ancestor_attachment' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.neck_child_same_finite_ancestor_attachment

/-- info: 'JainFirst.Unconditional.ContinuationBubbles.neck_child_separated_from_finite_ancestor' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBubbles.neck_child_separated_from_finite_ancestor
