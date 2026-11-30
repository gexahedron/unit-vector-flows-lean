module

public import JainFirst.Floer.AffineAnchoredEndCharts
public import JainFirst.NativeInterface.V2.AffineSpliceMargin
import all JainFirst.NativeInterface.V2.AffineSpliceCuts
import all JainFirst.NativeInterface.V2.AffineSpliceMargin
import all JainFirst.NativeInterface.V2.MarkedAffineSplice

/-! Finite choices of separated end radii, including a protected nodal cap. -/

public noncomputable section

open Complex Set
open scoped BigOperators

namespace JainFirst.NativeInterface.V2.MarkedAffineSplice

open Floer

variable {p c : ℕ}

/-- A prescribed set of separated radii can be increased by a common positive
amount while keeping their doubled caps disjoint. -/
theorem AffineEndRadii.exists_between (d : Domain p) (hp : 1 ≤ p) (L : Fin p → ℝ)
    (hL : ∀ i, 0 ≤ L i) (hs : ∀ i j, i ≠ j →
      2 * L i + 2 * L j < ‖(finiteCoordinate d i : ℂ) - (finiteCoordinate d j : ℂ)‖)
    (B : ℝ) (hB : 0 < B) : ∃ R : AffineEndRadii d hp, ∀ i, L i < R.input i ∧ R.input i < L i + B := by
  classical
  let G (q : Fin p × Fin p) := if q.1 = q.2 then B else
    ‖(finiteCoordinate d q.1 : ℂ) - (finiteCoordinate d q.2 : ℂ)‖ - 2 * L q.1 - 2 * L q.2
  have hG (q : Fin p × Fin p) : 0 < G q := by
    by_cases h : q.1 = q.2
    · simpa only [G, ite_eq_left h] using hB
    · simp only [G, ite_eq_right h]
      linarith [hs q.1 q.2 h]
  let F := insert B (Finset.univ.image G)
  have hBmem : B ∈ F := Finset.mem_insert_self _ _
  let m := F.min' ⟨B,hBmem⟩
  have hm : 0 < m := by
    have hmem : m ∈ F := Finset.min'_mem _ _
    rcases Finset.mem_insert.mp hmem with h | h
    · rwa [h]
    · obtain ⟨q, _, hq⟩ := Finset.mem_image.mp h
      exact hq ▸ hG q
  have hmB : m ≤ B := Finset.min'_le _ _ hBmem
  let ε := m / 8
  have hε : 0 < ε := div_pos hm (by norm_num)
  let a (i : Fin p) := L i + ε
  let u (i : Fin p) := ‖(finiteCoordinate d i : ℂ) - (affineOutputAnchor d hp : ℂ)‖ + 2 * a i
  have ha (i : Fin p) : 0 < a i := add_pos_of_nonneg_of_pos (hL i) hε
  refine ⟨⟨a, ha, ?_, 1 + ∑ i, u i, ?_⟩, ?_⟩
  · intro i j hij
    have hmem : G (i,j) ∈ F := Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨(i,j), Finset.mem_univ _, rfl⟩)
    have hmin : m ≤ G (i,j) := Finset.min'_le _ _ hmem
    change m ≤ (if i = j then B else _) at hmin
    rw [ite_eq_right hij] at hmin
    unfold a ε
    linarith
  · intro i
    have h := Finset.single_le_sum (f := u) (fun j _ ↦ by dsimp [u]; positivity [ha j]) (Finset.mem_univ i)
    change u i < 1 + ∑ j, u j
    linarith
  · intro i
    change L i < L i + ε ∧ L i + ε < L i + B
    dsimp [ε] at *
    constructor <;> linarith

private theorem padding_le_mark_gap (d : Domain p) (a j : Fin p) (hj : j ≠ a) :
    4 * coordinatePadding (finiteCoordinate d) a ≤ ‖(finiteCoordinate d a : ℂ) - (finiteCoordinate d j : ℂ)‖ := by
  rw [coordinatePadding_finite]
  rw [← ofReal_sub, norm_real, Real.norm_eq_abs]
  rcases lt_or_gt_of_ne hj with hlt | hgt
  · have ha : 0 < a.val := (Nat.zero_le _).trans_lt hlt
    have hgap : previousGap d a ≤ finiteCoordinate d a - finiteCoordinate d j := by
      rw [previousGap, dite_eq_left ha]
      exact sub_le_sub_left ((coordinate_strictMono d).monotone (Nat.le_sub_one_of_lt hlt)) _
    rw [abs_of_pos (sub_pos.mpr (coordinate_strictMono d hlt))]
    linarith [padding_le_previous d a]
  · have ha : a.val + 1 < p := (Nat.succ_le_of_lt hgt).trans_lt j.isLt
    have hgap : inputGap d a ≤ finiteCoordinate d j - finiteCoordinate d a := by
      change nextGap d a ≤ _
      rw [nextGap, dite_eq_left ha]
      exact sub_le_sub_right ((coordinate_strictMono d).monotone (Nat.succ_le_of_lt hgt)) _
    rw [abs_of_neg (sub_neg.mpr (coordinate_strictMono d hgt))]
    linarith [padding_le_next d a]

/-- Choose the root nodal cap and all child caps with strict room for the
actual repaired overlap. -/
theorem exists_affineEndRadii_for_margin (d : Domain p) (e : Domain c) (a : Fin p) (hp : 1 ≤ p)
    (hc : 1 ≤ c) : ∃ (R : AffineEndRadii d hp) (C : AffineEndRadii e hc),
    4 * coordinatePadding (finiteCoordinate d) a / 3 ≤ R.input a ∧
    ∀ j, 2 * C.input j ≤ childInputMargin d e a hc := by
  classical
  let P := coordinatePadding (finiteCoordinate d) a
  have hP : 0 < P := by
    dsimp only [P]
    rw [coordinatePadding_finite]
    exact padding_pos d a
  let L (i : Fin p) := if i = a then 4 * P / 3 else 0
  have hL (i : Fin p) : 0 ≤ L i := by
    unfold L
    split <;> positivity
  have hx (x y : Fin p) (h : x ≠ y) :
      0 < ‖(finiteCoordinate d x : ℂ) - (finiteCoordinate d y : ℂ)‖ := by
    rw [← ofReal_sub, norm_real, Real.norm_eq_abs, abs_pos]
    exact sub_ne_zero.mpr ((coordinate_strictMono d).injective.ne h)
  obtain ⟨R,hR⟩ := AffineEndRadii.exists_between d hp L hL (fun i j hij ↦ by
    by_cases hi : i = a
    · subst i
      simp only [L, ite_eq_left rfl, ite_eq_right (Ne.symm hij), mul_zero, add_zero]
      linarith [padding_le_mark_gap d a j (Ne.symm hij)]
    · by_cases hj : j = a
      · subst j
        simp only [L, ite_eq_right hi, ite_eq_left rfl, mul_zero, zero_add]
        rw [norm_sub_rev (finiteCoordinate d i : ℂ)]
        linarith [padding_le_mark_gap d a i hi]
      · simp only [L, ite_eq_right hi, ite_eq_right hj, mul_zero, add_zero]
        exact hx i j hij) P hP
  have hM := childInputMargin_pos d e a hc
  obtain ⟨C,hC⟩ := AffineEndRadii.exists_between e hc (fun _ ↦ 0) (fun _ ↦ le_rfl) (fun i j hij ↦ by
    simp only [mul_zero, add_zero, ← ofReal_sub, norm_real, Real.norm_eq_abs, abs_pos]
    exact sub_ne_zero.mpr ((coordinate_strictMono e).injective.ne hij))
    (childInputMargin d e a hc / 2) (by positivity)
  refine ⟨R,C,?_,fun j ↦ ?_⟩
  · simpa only [L, ite_eq_left rfl] using (hR a).1.le
  · linarith [(hC j).2]

end JainFirst.NativeInterface.V2.MarkedAffineSplice
