module

public import JainFirst.DiscBoundaryExpansion
public import JainFirst.Floer.Polygon
import all JainFirst.DiscBoundaryExpansion
import all JainFirst.Floer.Polygon
import JainFirst.Floer.V4.Cards.NodesDomains
import Mathlib.Order.Interval.Finset.Fin

/-!
Boundary values of the explicit expansion. The punctures open into ordered
closed intervals. Each original open side is sent to the open interval
preceding the corresponding new end, including the side across angle zero.
-/

public noncomputable section

open Complex Filter Function Set
open scoped BigOperators Topology

namespace JainFirst.DiscBoundaryExpansion

open Floer

set_option backward.isDefEq.respectTransparency false

/-- A positive angular margin for the first and last end intervals. -/
def epsilon {n : ℕ} (d : PolygonDomain n) : ℝ :=
  (2 * Real.pi - d.angle (Fin.last n)) / 4

/-- The constant rotation used to place the opened intervals in one turn. -/
def rotationAngle {n : ℕ} (d : PolygonDomain n) : ℝ :=
  Real.pi / 2 - (∑ i, d.angle i) / (2 * (n + 1 : ℝ)) + epsilon d

/-- The explicit radial expansion prior to restriction to the punctured surface. -/
def expandPoint {n : ℕ} (d : PolygonDomain n) (z : ℂ) : ℂ :=
  z * Complex.exp (((rotationAngle d - (∑ i, (1 - z / d.puncture i).arg) / (n + 1 : ℝ) : ℝ) : ℂ) *
    Complex.I)

def beginAngle {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) : ℝ :=
  d.angle i / 2 + (i.val : ℝ) * Real.pi / (n + 1 : ℝ) + epsilon d

def endAngle {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) : ℝ :=
  beginAngle d i + Real.pi / (n + 1 : ℝ)

theorem endAngle_eq {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    endAngle d i = d.angle i / 2 + ((i.val : ℝ) + 1) * Real.pi / (n + 1 : ℝ) + epsilon d := by
  unfold endAngle beginAngle
  ring

theorem angleRange {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    0 ≤ beginAngle d i ∧ beginAngle d i < endAngle d i ∧ endAngle d i < 2 * Real.pi := by
  have hN : (0 : ℝ) < n + 1 := by positivity
  have hε : 0 < epsilon d := by unfold epsilon; linarith [d.angle_lt (Fin.last n)]
  have hterm : 0 ≤ (i.val : ℝ) * Real.pi / (n + 1 : ℝ) := by positivity [Real.pi_pos]
  have hI : (i.val : ℝ) + 1 ≤ (n + 1 : ℝ) := by
    exact_mod_cast Nat.succ_le_of_lt i.isLt
  have hterm' : ((i.val : ℝ) + 1) * Real.pi / (n + 1 : ℝ) ≤ Real.pi := by
    apply (div_le_iff₀ hN).mpr
    rw [mul_comm Real.pi]
    exact mul_le_mul_of_nonneg_right hI Real.pi_pos.le
  refine ⟨?_, ?_, ?_⟩
  · unfold beginAngle
    linarith [d.angle_nonneg i]
  · unfold endAngle
    linarith [div_pos Real.pi_pos hN]
  · rw [endAngle_eq]
    unfold epsilon
    linarith [d.ordered.monotone (Fin.le_last i), d.angle_lt (Fin.last n)]

theorem endAngle_lt_beginAngle {n : ℕ} (d : PolygonDomain n) {i j : Fin (n + 1)} (hij : i < j) :
    endAngle d i < beginAngle d j := by
  rw [endAngle_eq, beginAngle]
  have hI : (i.val : ℝ) + 1 ≤ j.val := by
    exact_mod_cast Nat.succ_le_of_lt (Fin.lt_def.mp hij)
  have hterm := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hI Real.pi_pos.le)
    (show (0 : ℝ) ≤ n + 1 by positivity)
  linarith [d.ordered hij]

private theorem point_div_puncture {n : ℕ} (d : PolygonDomain n) (r t : ℝ) (j : Fin (n + 1)) :
    point r t / d.puncture j = point r (t - d.angle j) := by
  unfold point PolygonDomain.puncture
  rw [mul_div_assoc, ← Complex.exp_sub]
  rw [show (t : ℂ) * I - (d.angle j : ℂ) * I = ((t - d.angle j : ℝ) : ℂ) * I by push_cast; ring]

/-- On each circle the explicit map is the angular map with its fixed rotation. -/
theorem expandPoint_circle {n : ℕ} (d : PolygonDomain n) (r t : ℝ) :
    expandPoint d (point r t) = point r (rotationAngle d + angleMap d.angle r t) := by
  unfold expandPoint angleMap punctureArg
  simp only [point_div_puncture]
  unfold point
  rw [mul_assoc, ← Complex.exp_add]
  congr 2
  push_cast
  ring

private theorem one_sub_point_boundary_factor (t : ℝ) :
    1 - point 1 t = ((2 * Real.sin (t / 2) : ℝ) : ℂ) *
      Complex.exp (((t / 2 - Real.pi / 2 : ℝ) : ℂ) * I) := by
  let E : ℂ := Complex.exp (((t / 2 : ℝ) : ℂ) * I)
  let E' : ℂ := Complex.exp (-((t / 2 : ℝ) : ℂ) * I)
  have he : Complex.exp ((t : ℂ) * I) = E * E := by
    unfold E
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hei : E' * E = 1 := by
    unfold E E'
    rw [← Complex.exp_add, show -((t / 2 : ℝ) : ℂ) * I + ((t / 2 : ℝ) : ℂ) * I = 0 by ring,
      Complex.exp_zero]
  have hphase : Complex.exp (((t / 2 - Real.pi / 2 : ℝ) : ℂ) * I) = E * (-I) := by
    rw [show ((t / 2 - Real.pi / 2 : ℝ) : ℂ) * I =
      ((t / 2 : ℝ) : ℂ) * I + (-(Real.pi : ℂ) / 2) * I by push_cast; ring,
      Complex.exp_add, Complex.exp_neg_pi_div_two_mul_I]
  have hI : I * (-I) = 1 := by rw [mul_neg, I_mul_I, neg_neg]
  simp only [point, ofReal_one, one_mul]
  rw [he, hphase, ofReal_mul, ofReal_ofNat, ofReal_sin, Complex.sin]
  change 1 - E * E = 2 * ((E' - E) * I / 2) * (E * -I)
  calc
    1 - E * E = (E' - E) * E := by rw [sub_mul, hei]
    _ = 2 * ((E' - E) * I / 2) * (E * -I) := by
      rw [show 2 * ((E' - E) * I / 2) * (E * -I) = ((E' - E) * E) * (I * -I) by ring, hI, mul_one]

/-- The exact principal argument at a positive boundary angle difference. -/
theorem punctureArg_boundary_pos {t : ℝ} (h0 : 0 < t) (h2π : t < 2 * Real.pi) :
    punctureArg 1 t = t / 2 - Real.pi / 2 := by
  have hs : 0 < 2 * Real.sin (t / 2) :=
    mul_pos (by norm_num) (Real.sin_pos_of_pos_of_lt_pi (by linarith) (by linarith))
  rw [punctureArg, one_sub_point_boundary_factor, Complex.arg_real_mul _ hs, Complex.arg_exp_mul_I]
  exact (toIocMod_eq_self Real.two_pi_pos).mpr ⟨by linarith [Real.pi_pos], by linarith [Real.pi_pos]⟩

/-- The exact principal argument at a negative boundary angle difference. -/
theorem punctureArg_boundary_neg {t : ℝ} (h2π : -(2 * Real.pi) < t) (h0 : t < 0) :
    punctureArg 1 t = t / 2 + Real.pi / 2 := by
  have h : punctureArg 1 (t + 2 * Real.pi) = punctureArg 1 t := by
    unfold punctureArg point
    simp only [ofReal_one, one_mul]
    congr 2
    simpa only [Complex.ofReal_add, Complex.ofReal_mul, Complex.ofReal_ofNat] using
      Complex.exp_mul_I_periodic (t : ℂ)
  rw [← h, punctureArg_boundary_pos (by linarith) (by linarith)]
  ring

private def previousIndex {n : ℕ} (i : Fin (n + 1)) : Fin (n + 1) :=
  ⟨i.val - 1, (Nat.sub_le _ _).trans_lt i.isLt⟩

/-- The real lower endpoint of the original side, with the output wrapped. -/
def sideLowerAngle {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) : ℝ :=
  if i.val = 0 then d.angle (Fin.last n) - 2 * Real.pi else d.angle (previousIndex i)

/-- The real lower endpoint of the corresponding expanded side. -/
def expandedSideLowerAngle {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) : ℝ :=
  if i.val = 0 then endAngle d (Fin.last n) - 2 * Real.pi else endAngle d (previousIndex i)

private theorem previousIndex_lt {n : ℕ} {i : Fin (n + 1)} (hi : i.val ≠ 0) : previousIndex i < i :=
  Nat.sub_lt (Nat.pos_of_ne_zero hi) Nat.zero_lt_one

theorem expandedSideLowerAngle_lt {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    expandedSideLowerAngle d i < beginAngle d i := by
  by_cases hi : i.val = 0
  · rw [expandedSideLowerAngle, ite_eq_left hi]
    linarith [(angleRange d (Fin.last n)).2.2, (angleRange d i).1]
  · rw [expandedSideLowerAngle, ite_eq_right hi]
    exact endAngle_lt_beginAngle d (previousIndex_lt hi)

private def linearArg {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) (t : ℝ) (j : Fin (n + 1)) : ℝ :=
  (t - d.angle j) / 2 + Real.pi / 2 - (if j < i then Real.pi else 0)

private theorem punctureArg_on_side {n : ℕ} (d : PolygonDomain n) (i j : Fin (n + 1))
    {t : ℝ} (ht : t ∈ Ioo (sideLowerAngle d i) (d.angle i)) :
    punctureArg 1 (t - d.angle j) = linearArg d i t j := by
  by_cases hj : j < i
  · have hi : i.val ≠ 0 := by
      have ht' : j.val < i.val := hj
      omega
    have hprev : j ≤ previousIndex i := by
      change j.val ≤ i.val - 1
      have ht' : j.val < i.val := hj
      omega
    have hlow : d.angle (previousIndex i) < t := by
      simpa only [sideLowerAngle, ite_eq_right hi] using ht.1
    have hpos : 0 < t - d.angle j := sub_pos.mpr ((d.ordered.monotone hprev).trans_lt hlow)
    have hbig : t - d.angle j < 2 * Real.pi := by
      linarith [ht.2, d.angle_lt i, d.angle_nonneg j]
    rw [punctureArg_boundary_pos hpos hbig, linearArg, ite_eq_left hj]
    ring
  · have hneg : t - d.angle j < 0 :=
      sub_neg.mpr (ht.2.trans_le (d.ordered.monotone (le_of_not_gt hj)))
    have hlow : -(2 * Real.pi) < t - d.angle j := by
      by_cases hi : i.val = 0
      · have hleft : d.angle (Fin.last n) - 2 * Real.pi < t := by
          simpa only [sideLowerAngle, ite_eq_left hi] using ht.1
        linarith [d.ordered.monotone (Fin.le_last j)]
      · have hleft : d.angle (previousIndex i) < t := by
          simpa only [sideLowerAngle, ite_eq_right hi] using ht.1
        linarith [d.angle_nonneg (previousIndex i), d.angle_lt j]
    rw [punctureArg_boundary_neg hlow hneg, linearArg, ite_eq_right hj, sub_zero]

private theorem sum_lt_indicator {n : ℕ} (i : Fin (n + 1)) :
    (∑ j : Fin (n + 1), if j < i then Real.pi else 0) = (i.val : ℝ) * Real.pi := by
  have h : Finset.univ.filter (fun j : Fin (n + 1) ↦ j < i) = Finset.Iio i := by
    ext j
    simp
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero, h, Finset.sum_const, Fin.card_Iio, nsmul_eq_mul]

private theorem sum_linearArg {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) (t : ℝ) :
    (∑ j, linearArg d i t j) =
      ((n + 1 : ℝ) * t - ∑ j, d.angle j) / 2 + (n + 1 : ℝ) * (Real.pi / 2) - (i.val : ℝ) * Real.pi := by
  unfold linearArg
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, sum_lt_indicator]
  have hs : (∑ j : Fin (n + 1), (t - d.angle j) / 2) =
      ((n + 1 : ℝ) * t - ∑ j, d.angle j) / 2 := by
    simp only [div_eq_mul_inv, ← Finset.sum_mul, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]
  rw [hs]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.cast_succ]

private def sideLift {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) (t : ℝ) : ℝ :=
  t / 2 + (i.val : ℝ) * Real.pi / (n + 1 : ℝ) + epsilon d

/-- Along the open side preceding a mark, the rotated boundary angle has
slope one half and the offset selecting the same indexed side. -/
theorem rotation_add_angleMap_on_side {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) {t : ℝ}
    (ht : t ∈ Ioo (sideLowerAngle d i) (d.angle i)) :
    rotationAngle d + angleMap d.angle 1 t =
      t / 2 + (i.val : ℝ) * Real.pi / (n + 1 : ℝ) + epsilon d := by
  have hs : (∑ j, punctureArg 1 (t - d.angle j)) =
      ((n + 1 : ℝ) * t - ∑ j, d.angle j) / 2 + (n + 1 : ℝ) * (Real.pi / 2) - (i.val : ℝ) * Real.pi := by
    rw [← sum_linearArg d i t]
    exact Finset.sum_congr rfl (fun j _ ↦ punctureArg_on_side d i j ht)
  unfold rotationAngle angleMap
  rw [hs]
  have hN : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

/-- The contribution at a puncture from each distinct marked point. -/
theorem punctureArg_distinct_marks {n : ℕ} (d : PolygonDomain n) {i j : Fin (n + 1)}
    (hij : i ≠ j) :
    (1 - d.puncture i / d.puncture j).arg = (d.angle i - d.angle j) / 2 + Real.pi / 2 -
      (if j < i then Real.pi else 0) := by
  have he : d.puncture i = point 1 (d.angle i) := by simp [PolygonDomain.puncture, point]
  rw [he, point_div_puncture]
  change punctureArg 1 (d.angle i - d.angle j) = _
  rcases lt_or_gt_of_ne hij with h | h
  · rw [punctureArg_boundary_neg (by linarith [d.angle_lt j, d.angle_nonneg i])
      (sub_neg.mpr (d.ordered h)), ite_eq_right h.not_gt, sub_zero]
  · rw [punctureArg_boundary_pos (sub_pos.mpr (d.ordered h))
      (by linarith [d.angle_lt i, d.angle_nonneg j]), ite_eq_left h]
    ring

/-- The phase at a puncture as a function of the argument of its approaching
vector. -/
theorem puncture_expansion_angle {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) (u : ℝ) :
    d.angle i + rotationAngle d -
      (u + ∑ j ∈ Finset.univ.erase i, (1 - d.puncture i / d.puncture j).arg) / (n + 1 : ℝ) =
      beginAngle d i + (Real.pi / 2 - u) / (n + 1 : ℝ) := by
  have hsum : (∑ j ∈ Finset.univ.erase i, (1 - d.puncture i / d.puncture j).arg) =
      (∑ j ∈ Finset.univ.erase i, linearArg d i (d.angle i) j) := by
    apply Finset.sum_congr rfl
    intro j hj
    exact punctureArg_distinct_marks d ((Finset.mem_erase.mp hj).1).symm
  have herase := Finset.sum_erase_add Finset.univ (linearArg d i (d.angle i)) (Finset.mem_univ i)
  rw [show linearArg d i (d.angle i) i = Real.pi / 2 by simp [linearArg], sum_linearArg] at herase
  rw [hsum, eq_sub_of_add_eq herase]
  unfold rotationAngle beginAngle
  have hN : (n + 1 : ℝ) ≠ 0 := by positivity
  field_simp
  ring

private theorem sideLift_lower {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    sideLift d i (sideLowerAngle d i) = expandedSideLowerAngle d i := by
  by_cases hi : i.val = 0
  · rw [sideLift, sideLowerAngle, ite_eq_left hi, expandedSideLowerAngle, ite_eq_left hi,
      endAngle_eq, Fin.val_last, hi]
    have hN : (n + 1 : ℝ) ≠ 0 := by positivity
    rw [mul_div_cancel_left₀ _ hN]
    simp only [Nat.cast_zero, zero_mul, zero_div, add_zero]
    ring
  · rw [sideLift, sideLowerAngle, ite_eq_right hi, expandedSideLowerAngle, ite_eq_right hi, endAngle_eq]
    have hv : ((previousIndex i).val : ℝ) + 1 = (i.val : ℝ) := by
      exact_mod_cast Nat.sub_add_cancel (Nat.pos_of_ne_zero hi)
    rw [hv]

private theorem sideLift_image {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    sideLift d i '' Ioo (sideLowerAngle d i) (d.angle i) =
      Ioo (expandedSideLowerAngle d i) (beginAngle d i) := by
  have hmono : StrictMono (sideLift d i) := by
    intro s t hst
    unfold sideLift
    linarith
  have hhi : sideLift d i (d.angle i) = beginAngle d i := rfl
  ext u
  constructor
  · rintro ⟨t, ht, rfl⟩
    rw [← sideLift_lower d i, ← hhi]
    exact ⟨hmono ht.1, hmono ht.2⟩
  · intro hu
    let t := 2 * (u - (i.val : ℝ) * Real.pi / (n + 1 : ℝ) - epsilon d)
    have he : sideLift d i t = u := by
      unfold sideLift t
      ring
    rw [← sideLift_lower d i, ← hhi, ← he] at hu
    exact ⟨t, ⟨hmono.lt_iff_lt.mp hu.1, hmono.lt_iff_lt.mp hu.2⟩, he⟩

theorem expandPoint_on_side_angle {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) {t : ℝ}
    (ht : t ∈ Ioo (sideLowerAngle d i) (d.angle i)) :
    expandPoint d (Complex.exp ((t : ℂ) * I)) =
      Complex.exp (((t / 2 + (i.val : ℝ) * Real.pi / (n + 1 : ℝ) + epsilon d : ℝ) : ℂ) * I) := by
  simpa only [point, ofReal_one, one_mul, rotation_add_angleMap_on_side d i ht] using expandPoint_circle d 1 t

/-- The open boundary arc at each side index maps onto the open arc between
its two corresponding new end intervals. -/
theorem expandPoint_image_side {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    expandPoint d '' d.side i =
      (fun t : ℝ ↦ Complex.exp ((t : ℂ) * I)) ''
        Ioo (expandedSideLowerAngle d i) (beginAngle d i) := by
  let E : ℝ → ℂ := fun t ↦ Complex.exp ((t : ℂ) * I)
  change expandPoint d '' (E '' Ioo (sideLowerAngle d i) (d.angle i)) =
    E '' Ioo (expandedSideLowerAngle d i) (beginAngle d i)
  rw [← sideLift_image d i, Set.image_image, Set.image_image]
  apply Set.image_congr
  intro t ht
  exact expandPoint_on_side_angle d i ht

/-- The boundary image identity in the actual punctured-surface subtype. -/
theorem expandPoint_image_side_subtype {n : ℕ} (d : PolygonDomain n) (i : Fin (n + 1)) :
    (fun z : d.surface ↦ expandPoint d z.val) '' {z | z.val ∈ d.side i} =
      (fun t : ℝ ↦ Complex.exp ((t : ℂ) * I)) ''
        Ioo (expandedSideLowerAngle d i) (beginAngle d i) := by
  rw [← expandPoint_image_side d i]
  ext z
  constructor
  · rintro ⟨w, hw, hz⟩
    exact ⟨w.val, hw, hz⟩
  · rintro ⟨w, hw, hz⟩
    exact ⟨⟨w, d.side_subset_surface i hw⟩, hw, hz⟩

end JainFirst.DiscBoundaryExpansion
