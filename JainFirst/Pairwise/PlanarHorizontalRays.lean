module

public import JainFirst.Pairwise.PlanarHorizontalEnds

@[expose] public noncomputable section

open Set Topology
open scoped ContDiff Manifold

namespace JainFirst.Pairwise.GraphTrace

/-- In the surgery rotation, the outgoing tail is an exact horizontal ray. -/
theorem horizontalPlanarArc_outgoing_coordinates {R : ℝ} (hR : 0 < R)
    (κ : ℝ) {ν : ℂ} (hν : ν.re = -ν.im) (q : ℝ) (hq : q < -5 * R) :
    horizontalPlanarArc R κ ν q =
      ⟨-ν.im * (2 * q + 4 * R), -4 * R * ν.im⟩ := by
  rw [horizontalPlanarArc, horizontalPlanarHeight_outgoing hR κ q hq]
  apply Complex.ext <;> simp [hν] <;> ring

/-- The two incoming tails are horizontal, with distinct constant heights. -/
theorem horizontalPlanarArc_incoming_coordinates {R : ℝ} (hR : 0 < R)
    (κ : ℝ) {ν : ℂ} (hν : ν.re = -ν.im) (q : ℝ) (hq : 5 * R < q) :
    horizontalPlanarArc R κ ν q =
      ⟨-ν.im * (2 * q - 4 * R * (κ + 1)), 4 * R * (κ + 1) * ν.im⟩ := by
  rw [horizontalPlanarArc, horizontalPlanarHeight_incoming hR κ q hq]
  apply Complex.ext <;> simp [hν] <;> ring

theorem horizontalPlanarArc_outgoing_right {R : ℝ} (hR : 0 < R)
    (κ : ℝ) {ν : ℂ} (hν : ν.re = -ν.im) (hνpos : 0 < ν.im)
    (q : ℝ) (hq : q < -5 * R) :
    6 * R * ν.im < (horizontalPlanarArc R κ ν q).re := by
  rw [horizontalPlanarArc_outgoing_coordinates hR κ hν q hq]
  dsimp only
  nlinarith [mul_lt_mul_of_pos_right hq hνpos]

theorem horizontalPlanarArc_incoming_left {R : ℝ} (hR : 0 < R)
    (κ : ℝ) (hκ : κ ^ 2 = 1) {ν : ℂ}
    (hν : ν.re = -ν.im) (hνpos : 0 < ν.im)
    (q : ℝ) (hq : 5 * R < q) :
    (horizontalPlanarArc R κ ν q).re < -2 * R * ν.im := by
  rw [horizontalPlanarArc_incoming_coordinates hR κ hν q hq]
  dsimp only
  rcases sq_eq_one_iff.mp hκ with h | h <;> subst κ <;>
    nlinarith [mul_lt_mul_of_pos_right hq hνpos, mul_pos hR hνpos]

theorem horizontalPlanarArc_incoming_disjoint {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν.re = -ν.im) (hνpos : 0 < ν.im) :
    Disjoint (horizontalPlanarArc R 1 ν '' Ioi (5 * R))
      (horizontalPlanarArc R (-1) ν '' Ioi (5 * R)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨q, hq, rfl⟩ ⟨t, ht, he⟩
  have hi := congrArg Complex.im he
  rw [horizontalPlanarArc_incoming_coordinates hR (-1) hν t ht,
    horizontalPlanarArc_incoming_coordinates hR 1 hν q hq] at hi
  dsimp only at hi
  nlinarith [mul_pos hR hνpos]

theorem horizontalPlanarArc_outgoing_incoming_disjoint {R : ℝ} (hR : 0 < R)
    (κ κ' : ℝ) (hκ' : κ' ^ 2 = 1) {ν : ℂ}
    (hν : ν.re = -ν.im) (hνpos : 0 < ν.im) :
    Disjoint (horizontalPlanarArc R κ ν '' Iio (-5 * R))
      (horizontalPlanarArc R κ' ν '' Ioi (5 * R)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨q, hq, rfl⟩ ⟨t, ht, he⟩
  have hr := congrArg Complex.re he
  have ho := horizontalPlanarArc_outgoing_right hR κ hν hνpos q hq
  have hi := horizontalPlanarArc_incoming_left hR κ' hκ' hν hνpos t ht
  rw [hr] at hi
  nlinarith [mul_pos hR hνpos]

/-- The two incoming extensions remain disjoint throughout the bends,
not only after they become horizontal. -/
theorem horizontalPlanarArc_incoming_extensions_disjoint {R : ℝ} (hR : 0 < R)
    {ν : ℂ} (hν : ν ≠ 0) :
    Disjoint (horizontalPlanarArc R 1 ν '' Ioi (3 * R))
      (horizontalPlanarArc R (-1) ν '' Ioi (3 * R)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨q, hq, rfl⟩ ⟨t, ht, he⟩
  have hb := congrArg (fun z : ℂ => (ν⁻¹ * z).re) he
  simp only [horizontalPlanarArc_base R (-1) hν, horizontalPlanarArc_base R 1 hν] at hb
  subst t
  have hi := congrArg (fun z : ℂ => (ν⁻¹ * z).im) he
  simp only [horizontalPlanarArc] at hi
  simp only [← mul_assoc, inv_mul_cancel₀ hν, one_mul, Complex.add_im,
    Complex.ofReal_im, Complex.mul_im, Complex.I_re, Complex.ofReal_re,
    Complex.I_im, zero_mul, one_mul, zero_add] at hi
  exact (ne_of_lt (horizontalPlanarHeight_incoming_separated hR hq)) hi.symm

/-- The retained base coordinate separates the entire outgoing modification
from both incoming modifications. -/
theorem horizontalPlanarArc_outgoing_incoming_extensions_disjoint {R : ℝ} (hR : 0 < R)
    (κ κ' : ℝ) {ν : ℂ} (hν : ν ≠ 0) :
    Disjoint (horizontalPlanarArc R κ ν '' Iio (-3 * R))
      (horizontalPlanarArc R κ' ν '' Ioi (3 * R)) := by
  apply Set.disjoint_left.mpr
  rintro z ⟨q, hq, rfl⟩ ⟨t, ht, he⟩
  have hb := congrArg (fun z : ℂ => (ν⁻¹ * z).re) he
  simp only [horizontalPlanarArc_base R κ' hν, horizontalPlanarArc_base R κ hν] at hb
  change q < -3 * R at hq
  change 3 * R < t at ht
  linarith

/-- The whole rounded handle is already on an unchanged straight piece
where an incoming planar end is modified. -/
theorem roundedHandle_time_large_of_base_large {R : ℝ} (hR : 0 < R)
    (p : ℝ × Circle) (hq : 3 * R ≤ |(roundedHandleBase R p).1|) :
    R < |p.1| := by
  have hf := roundedRadius_upper_bound hR p.1
  have hc : |(p.2 : ℂ).re| ≤ 1 := by
    simpa only [Circle.norm_coe] using Complex.abs_re_le_norm (p.2 : ℂ)
  have hbase : |(roundedHandleBase R p).1| ≤ RoundedAbsoluteValue.scaled R p.1 := by
    simp only [roundedHandleBase, abs_mul, abs_of_pos (RoundedAbsoluteValue.scaled_pos hR p.1)]
    nlinarith [mul_le_mul_of_nonneg_right hc (RoundedAbsoluteValue.scaled_pos hR p.1).le]
  linarith

end JainFirst.Pairwise.GraphTrace
