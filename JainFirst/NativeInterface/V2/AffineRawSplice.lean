module

public import JainFirst.NativeInterface.V2.AffineSpliceCuts
public import JainFirst.NativeInterface.V2.AffineSpliceLimits
import all JainFirst.NativeInterface.V2.AffineSpliceCuts
import all JainFirst.NativeInterface.V2.AffineSpliceLimits
import all JainFirst.NativeInterface.V2.MarkedAffineSplice
import all JainFirst.NativeInterface.V2.TriangleGauge
import all JainFirst.NativeInterface.V2.EdgeContraction

/-!
The cut radii and the real coordinate splice are defined on raw coordinate
lists. At zero dilation the list repeats the sewn mark. Every other mark
that was distinct keeps its separation, even in the longer list.
-/

open Complex Function Set
open scoped ContDiff

public noncomputable section

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open EdgeContraction

set_option backward.isDefEq.respectTransparency false

variable {p c : ℕ}

/-- The gap immediately before this finite mark, using one at the first slot. -/
def coordinatePreviousGap (xs : Fin p → ℝ) (a : Fin p) : ℝ :=
  if _h : 0 < a.val then xs a - xs ⟨a.val - 1, (Nat.sub_le _ _).trans_lt a.isLt⟩ else 1

private theorem previousGap_eq_coordinatePreviousGap (d : Domain p) (a : Fin p) :
    previousGap d a = coordinatePreviousGap (finiteCoordinate d) a := rfl

def coordinatePadding (xs : Fin p → ℝ) (a : Fin p) : ℝ :=
  coordinatePreviousGap xs a * coordinateGap xs a / (4 * (coordinatePreviousGap xs a + coordinateGap xs a))

def coordinateInnerRadius (xs : Fin p → ℝ) (a : Fin p) (r : ℝ) : ℝ := r * coordinateGap xs a

def coordinateCutCenter (xs : Fin p → ℝ) (a : Fin p) (r : ℝ) : ℝ := xs a + coordinateInnerRadius xs a r

def coordinateOuterRadius (xs : Fin p → ℝ) (a : Fin p) (r : ℝ) : ℝ :=
  coordinateInnerRadius xs a r + coordinatePadding xs a

/-- Place a child point in the parent's finite half-plane coordinate. -/
def coordinateChildPoint (xs : Fin p → ℝ) (ys : Fin c → ℝ) (a : Fin p) (hc : 1 ≤ c) (r : ℝ) (w : ℂ) : ℂ :=
  (xs a : ℂ) + (coordinateDilation xs ys a hc r : ℂ) * (w - (ys ⟨0, hc⟩ : ℂ))

theorem cutCenter_eq_coordinateCutCenter (d : Domain p) (a : Fin p) (r : ℝ) :
    cutCenter d a r = coordinateCutCenter (finiteCoordinate d) a r := by
  unfold cutCenter coordinateCutCenter coordinateInnerRadius
  rw [inputGap_eq_coordinateGap]

theorem innerRadius_eq_coordinateInnerRadius (d : Domain p) (a : Fin p) (r : ℝ) :
    innerRadius d a r = coordinateInnerRadius (finiteCoordinate d) a r := by
  unfold innerRadius coordinateInnerRadius
  rw [inputGap_eq_coordinateGap]

theorem outerRadius_eq_coordinateOuterRadius (d : Domain p) (a : Fin p) (r : ℝ) :
    outerRadius d a r = coordinateOuterRadius (finiteCoordinate d) a r := by
  unfold outerRadius coordinateOuterRadius padding coordinatePadding
  rw [innerRadius_eq_coordinateInnerRadius, inputGap_eq_coordinateGap, previousGap_eq_coordinatePreviousGap]

theorem coordinateChildPoint_zero (xs : Fin p → ℝ) (ys : Fin c → ℝ) (a : Fin p) (hc : 1 ≤ c) (w : ℂ) :
    coordinateChildPoint xs ys a hc 0 w = (xs a : ℂ) := by
  simp only [coordinateChildPoint, coordinateDilation_zero, ofReal_zero, zero_mul, add_zero]

theorem contDiffAt_boundaryCayleyCoordinate {t : ℝ} (ht : t ∈ Ioo 0 (2 * Real.pi)) :
    ContDiffAt ℝ ∞ boundaryCayleyCoordinate t := by
  have ha : ContDiff ℝ ∞ (fun x : ℝ ↦ x / 2) := contDiff_id.div_const 2
  unfold boundaryCayleyCoordinate
  exact ((Real.contDiff_cos.comp ha).contDiffAt.neg).fun_div
    (Real.contDiff_sin.comp ha).contDiffAt (sin_half_pos ht).ne'

section SmoothCoordinates

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {x : E}

theorem contDiffAt_finiteCoordinate {d : E → Domain p}
    (hd : ContDiffAt ℝ ∞ (fun u ↦ (d u).angle) x) (a : Fin p) :
    ContDiffAt ℝ ∞ (fun u ↦ finiteCoordinate (d u) a) x :=
  (contDiffAt_boundaryCayleyCoordinate (angle_gap_mem (d x) a)).comp x
    ((contDiffAt_pi.mp hd a.succ).sub (contDiffAt_pi.mp hd 0))

theorem contDiffAt_coordinateGap {xs : E → Fin p → ℝ}
    (hs : ContDiffAt ℝ ∞ xs x) (a : Fin p) : ContDiffAt ℝ ∞ (fun u ↦ coordinateGap (xs u) a) x := by
  by_cases h : a.val + 1 < p
  · simp only [coordinateGap, dite_eq_left h]
    exact (contDiffAt_pi.mp hs ⟨a.val + 1, h⟩).sub (contDiffAt_pi.mp hs a)
  · simp only [coordinateGap, dite_eq_right h]
    exact contDiffAt_const

theorem contDiffAt_coordinatePreviousGap {xs : E → Fin p → ℝ}
    (hs : ContDiffAt ℝ ∞ xs x) (a : Fin p) :
    ContDiffAt ℝ ∞ (fun u ↦ coordinatePreviousGap (xs u) a) x := by
  by_cases h : 0 < a.val
  · simp only [coordinatePreviousGap, dite_eq_left h]
    exact (contDiffAt_pi.mp hs a).sub (contDiffAt_pi.mp hs ⟨a.val - 1, (Nat.sub_le _ _).trans_lt a.isLt⟩)
  · simp only [coordinatePreviousGap, dite_eq_right h]
    exact contDiffAt_const

theorem contDiffAt_coordinateWidth {ys : E → Fin c → ℝ}
    (hs : ContDiffAt ℝ ∞ ys x) (hc : 1 ≤ c) : ContDiffAt ℝ ∞ (fun u ↦ coordinateWidth (ys u) hc) x :=
  (contDiffAt_pi.mp hs ⟨c - 1, by omega⟩).sub (contDiffAt_pi.mp hs ⟨0, hc⟩)

theorem contDiffAt_coordinateDilation {xs : E → Fin p → ℝ} {ys : E → Fin c → ℝ} {s : E → ℝ}
    (hx : ContDiffAt ℝ ∞ xs x) (hy : ContDiffAt ℝ ∞ ys x) (hs : ContDiffAt ℝ ∞ s x)
    (a : Fin p) (hc : 1 ≤ c) (hden : coordinateGap (xs x) a + coordinateWidth (ys x) hc ≠ 0) :
    ContDiffAt ℝ ∞ (fun u ↦ coordinateDilation (xs u) (ys u) a hc (s u)) x := by
  let hgap := contDiffAt_coordinateGap hx a
  let hw := contDiffAt_coordinateWidth hy hc
  exact ((contDiffAt_const.mul hs).mul hgap).fun_div (hgap.add hw) hden

theorem contDiffAt_coordinatePadding {xs : E → Fin p → ℝ} (hx : ContDiffAt ℝ ∞ xs x)
    (a : Fin p) (hden : coordinatePreviousGap (xs x) a + coordinateGap (xs x) a ≠ 0) :
    ContDiffAt ℝ ∞ (fun u ↦ coordinatePadding (xs u) a) x := by
  let hp := contDiffAt_coordinatePreviousGap hx a
  let hg := contDiffAt_coordinateGap hx a
  exact (hp.mul hg).fun_div (contDiffAt_const.mul (hp.add hg)) (mul_ne_zero (by norm_num) hden)

theorem contDiffAt_coordinateSplice {xs : E → Fin p → ℝ} {ys : E → Fin c → ℝ} {s : E → ℝ}
    (hx : ContDiffAt ℝ ∞ xs x) (hy : ContDiffAt ℝ ∞ ys x) (hs : ContDiffAt ℝ ∞ s x)
    (a : Fin p) (hc : 1 ≤ c) (hden : coordinateGap (xs x) a + coordinateWidth (ys x) hc ≠ 0) :
    ContDiffAt ℝ ∞ (fun u ↦ coordinateSplice (xs u) (ys u) a hc (s u)) x := by
  apply contDiffAt_pi.mpr
  intro i
  obtain ⟨j, rfl⟩ := (spliceInputEquiv a hc).surjective i
  cases j with
  | inl j =>
    change ContDiffAt ℝ ∞ (fun u ↦ coordinateSplice (xs u) (ys u) a hc (s u) (spliceInput a hc (.inl j))) x
    simp only [coordinateSplice_parent]
    exact contDiffAt_pi.mp hx j.val
  | inr j =>
    change ContDiffAt ℝ ∞ (fun u ↦ coordinateSplice (xs u) (ys u) a hc (s u) (spliceInput a hc (.inr j))) x
    simp only [coordinateSplice_child]
    exact (contDiffAt_pi.mp hx a).add ((contDiffAt_coordinateDilation hx hy hs a hc hden).mul
      ((contDiffAt_pi.mp hy j).sub (contDiffAt_pi.mp hy ⟨0, hc⟩)))

end SmoothCoordinates

/-- This coordinate is the only copy of its value in the list. -/
def CoordinateSeparated (xs : Fin p → ℝ) (a : Fin p) : Prop := ∀ j, xs j = xs a → j = a

theorem coordinateGap_pos_of_separated {xs : Fin p → ℝ} (hm : Monotone xs) (a : Fin p)
    (hsep : CoordinateSeparated xs a) : 0 < coordinateGap xs a := by
  unfold coordinateGap
  split
  · rename_i h
    let j : Fin p := ⟨a.val + 1, h⟩
    have hj : a < j := Nat.lt_succ_self _
    exact sub_pos.mpr (lt_of_le_of_ne (hm hj.le) (fun he ↦ hj.ne' (hsep j he.symm)))
  · exact one_pos

theorem coordinatePreviousGap_pos_of_separated {xs : Fin p → ℝ} (hm : Monotone xs) (a : Fin p)
    (hsep : CoordinateSeparated xs a) : 0 < coordinatePreviousGap xs a := by
  unfold coordinatePreviousGap
  split
  · rename_i h
    let j : Fin p := ⟨a.val - 1, (Nat.sub_le _ _).trans_lt a.isLt⟩
    have hj : j < a := Nat.sub_lt h Nat.zero_lt_one
    exact sub_pos.mpr (lt_of_le_of_ne (hm hj.le) (fun he ↦ hj.ne (hsep j he)))
  · exact one_pos

theorem coordinateWidth_nonneg_of_monotone {ys : Fin c → ℝ} (hm : Monotone ys) (hc : 1 ≤ c) :
    0 ≤ coordinateWidth ys hc := sub_nonneg.mpr (hm (Nat.zero_le _))

theorem coordinateSplice_zero_monotone {xs : Fin p → ℝ} (hm : Monotone xs) (ys : Fin c → ℝ)
    (a : Fin p) (hc : 1 ≤ c) : Monotone (coordinateSplice xs ys a hc 0) := by
  intro j k hjk
  obtain ⟨j, rfl⟩ := (spliceInputEquiv a hc).surjective j
  obtain ⟨k, rfl⟩ := (spliceInputEquiv a hc).surjective k
  change (spliceInput a hc j).val ≤ (spliceInput a hc k).val at hjk
  change coordinateSplice xs ys a hc 0 (spliceInput a hc j) ≤ coordinateSplice xs ys a hc 0 (spliceInput a hc k)
  rcases j with j | j <;> rcases k with k | k
  · simp only [coordinateSplice_parent]
    simp only [spliceInput_parent_val, spliceParentIndex] at hjk
    apply hm
    change j.val.val ≤ k.val.val
    split_ifs at hjk <;> omega
  · simp only [coordinateSplice_parent, coordinateSplice_child, coordinateDilation_zero, zero_mul, add_zero]
    have hk := k.isLt
    have hj : j.val.val ≠ a.val := fun h ↦ j.property (Fin.ext h)
    simp only [spliceInput_parent_val, spliceInput_child_val, spliceParentIndex] at hjk
    apply hm
    change j.val.val ≤ a.val
    split_ifs at hjk <;> omega
  · simp only [coordinateSplice_parent, coordinateSplice_child, coordinateDilation_zero, zero_mul, add_zero]
    have hk : k.val.val ≠ a.val := fun h ↦ k.property (Fin.ext h)
    simp only [spliceInput_parent_val, spliceInput_child_val, spliceParentIndex] at hjk
    apply hm
    change a.val ≤ k.val.val
    split_ifs at hjk <;> omega
  · simp only [coordinateSplice_child, coordinateDilation_zero, zero_mul, add_zero, le_rfl]

theorem coordinateSplice_zero_separates {xs : Fin p → ℝ} (ys : Fin c → ℝ)
    (a : Fin p) (hc : 1 ≤ c) (i : {j : Fin p // j ≠ a}) (hi : CoordinateSeparated xs i.val) :
    CoordinateSeparated (coordinateSplice xs ys a hc 0) (spliceInput a hc (.inl i)) := by
  intro j hj
  obtain ⟨k, rfl⟩ := (spliceInputEquiv a hc).surjective j
  change coordinateSplice xs ys a hc 0 (spliceInput a hc k) = _ at hj
  change spliceInput a hc k = _
  cases k with
  | inl j =>
    rw [coordinateSplice_parent, coordinateSplice_parent] at hj
    exact congrArg (fun q ↦ spliceInput a hc (.inl q)) (Subtype.ext (hi j.val hj))
  | inr j =>
    simp only [coordinateSplice_child, coordinateSplice_parent, coordinateDilation_zero, zero_mul, add_zero] at hj
    exact (i.property (hi a hj).symm).elim

end JainFirst.NativeInterface.V2.MarkedAffineSplice
