module

public import JainFirst.Floer.ConsecutiveMarkBlockMasks
public import JainFirst.NativeInterface.V2.AnnularBlockUniqueness
public import JainFirst.NativeInterface.V2.MarkedAffineSplice
public import JainFirst.NativeInterface.V2.AffineSignedSpliceCuts
import all JainFirst.Floer.ConsecutiveMarkBlockMasks

/-! At most one consecutive block prescribes a pair at a given point. -/

open Complex Metric Set
open scoped BigOperators

public noncomputable section

namespace JainFirst.NativeInterface.V2

open Floer MarkedAffineSplice

variable {n : ℕ} {x : Fin n → ℝ} {w : ℂ}

namespace ConsecutiveMarkBlock

theorem neighbor_outside {B : ConsecutiveMarkBlock n} {j : Fin n} (h : B.IsNeighbor j) :
    j ∉ Icc B.first B.last := by
  intro hI
  rcases h with hl | hr
  · exact (B.leftNeighbor_lt hl).not_ge hI.1
  · exact (B.last_lt_rightNeighbor hr).not_ge hI.2

/-- Outside the interval an adjacent mark realizes a no larger gap to the center. -/
theorem exists_neighbor_dist_le (B : ConsecutiveMarkBlock n) (hx : Monotone x)
    {j : Fin n} (hj : j ∉ Icc B.first B.last) :
    ∃ i, B.IsNeighbor i ∧ |x i - x B.first| ≤ |x j - x B.first| := by
  by_cases h : j < B.first
  · have hL : 0 < B.first.val := (Nat.zero_le j.val).trans_lt h
    let i : Fin n := ⟨B.first.val - 1,by omega⟩
    have hi : B.leftNeighbor = some i := B.leftNeighbor_eq_some hL
    have hjI : j ≤ i := by
      change j.val ≤ B.first.val - 1
      omega
    refine ⟨i,Or.inl hi,?_⟩
    rw [abs_of_nonpos (sub_nonpos.mpr (hx (B.leftNeighbor_lt hi).le)),
      abs_of_nonpos (sub_nonpos.mpr (hx h.le))]
    exact neg_le_neg (sub_le_sub_right (hx hjI) _)
  · have hRight : B.last < j := lt_of_not_ge (fun h' ↦ hj ⟨le_of_not_gt h,h'⟩)
    have hn : B.last.val + 1 < n := (Nat.succ_le_of_lt hRight).trans_lt j.isLt
    let i : Fin n := ⟨B.last.val + 1,hn⟩
    have hi : B.rightNeighbor = some i := B.rightNeighbor_eq_some hn
    have hiJ : i ≤ j := Nat.succ_le_of_lt hRight
    refine ⟨i,Or.inr hi,?_⟩
    rw [abs_of_nonneg (sub_nonneg.mpr (hx (B.first_le_last.trans (B.last_lt_rightNeighbor hi).le))),
      abs_of_nonneg (sub_nonneg.mpr (hx (B.first_le_last.trans hRight.le)))]
    exact sub_le_sub_right (hx hiJ) _

end ConsecutiveMarkBlock

/-- An active mask is inside half the distance to every exterior mark. -/
theorem blockMask_exterior_lt (hx : StrictMono x) {B : ConsecutiveMarkBlock n}
    (h : blockMask x B w ≠ 0) {j : Fin n} (hj : j ∉ Icc B.first B.last) :
    2 * B.radius x w < |x j - x B.first| := by
  obtain ⟨i,hi,hGap⟩ := B.exists_neighbor_dist_le hx.monotone hj
  exact (blockMask_neighbor_lt hx h hi).trans_le hGap

private def markedBlock (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) : Set ℂ :=
  (fun i ↦ (x i : ℂ)) '' Icc B.first B.last

private theorem markedBlock_diameter (B : ConsecutiveMarkBlock n) (hx : Monotone x) :
    ∀ a ∈ markedBlock x B, ∀ b ∈ markedBlock x B, dist a b ≤ B.width x := by
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  rw [dist_eq_norm,← ofReal_sub,norm_real,Real.norm_eq_abs]
  exact abs_le.2 ⟨by unfold ConsecutiveMarkBlock.width; linarith only [hx hi.1,hx hj.2],
    by unfold ConsecutiveMarkBlock.width; linarith only [hx hi.2,hx hj.1]⟩

private theorem markedBlock_exterior (B : ConsecutiveMarkBlock n) (hx : StrictMono x)
    (h : blockMask x B w ≠ 0) :
    ∀ a ∈ range (fun i ↦ (x i : ℂ)) \ markedBlock x B, 2 * dist w (x B.first : ℂ) < dist a (x B.first : ℂ) := by
  rintro _ ⟨⟨i,rfl⟩,hi⟩
  rw [dist_eq_norm,dist_eq_norm,← ofReal_sub,norm_real,Real.norm_eq_abs]
  exact blockMask_exterior_lt hx h (fun hI ↦ hi ⟨i,hI,rfl⟩)

/-- At a point away from the marks, only one consecutive interval can be active. -/
theorem blockMask_eq_zero_of_ne_active (hx : StrictMono x) (hw : ∀ i, w ≠ (x i : ℂ))
    {B C : ConsecutiveMarkBlock n} (hBC : B ≠ C) (hB : blockMask x B w ≠ 0) :
    blockMask x C w = 0 := by
  by_contra hC
  have hb : B.first ∈ Icc B.first B.last := ⟨le_rfl,B.first_le_last⟩
  have hc : C.first ∈ Icc C.first C.last := ⟨le_rfl,C.first_le_last⟩
  have hBW : (3 / 2 : ℝ) * B.width x < dist w (x B.first : ℂ) := by
    rw [dist_eq_norm]
    exact blockMask_width_lt hx (norm_pos_iff.mpr (sub_ne_zero.mpr (hw B.first))) hB
  have hCW : (3 / 2 : ℝ) * C.width x < dist w (x C.first : ℂ) := by
    rw [dist_eq_norm]
    exact blockMask_width_lt hx (norm_pos_iff.mpr (sub_ne_zero.mpr (hw C.first))) hC
  have hMarks : markedBlock x B = markedBlock x C :=
    annularBlock_eq_of_active (image_subset_range _ _) (image_subset_range _ _) ⟨_,hb,rfl⟩ ⟨_,hc,rfl⟩
      (markedBlock_diameter B hx.monotone) (markedBlock_diameter C hx.monotone)
      (markedBlock_exterior B hx hB) (markedBlock_exterior C hx hC) hBW hCW
  have hInj : Function.Injective (fun i ↦ (x i : ℂ)) := ofReal_injective.comp hx.injective
  have hEq : Icc B.first B.last = Icc C.first C.last :=
    (Set.image_injective.mpr hInj) hMarks
  have hbC : B.first ∈ Icc C.first C.last := hEq ▸ hb
  have hcB : C.first ∈ Icc B.first B.last := hEq.symm ▸ hc
  have hlC : B.last ∈ Icc C.first C.last :=
    hEq ▸ (show B.last ∈ Icc B.first B.last from ⟨B.first_le_last,le_rfl⟩)
  have hlB : C.last ∈ Icc B.first B.last :=
    hEq.symm ▸ (show C.last ∈ Icc C.first C.last from ⟨C.first_le_last,le_rfl⟩)
  apply hBC
  exact Subtype.ext (Prod.ext (le_antisymm hcB.1 hbC.1) (le_antisymm hlC.2 hlB.2))

theorem blockMask_sum_le_one (hx : StrictMono x) (hw : ∀ i, w ≠ (x i : ℂ)) :
    (∑ B : ConsecutiveMarkBlock n, blockMask x B w) ≤ 1 := by
  classical
  by_cases h : ∃ B : ConsecutiveMarkBlock n, blockMask x B w ≠ 0
  · obtain ⟨B,hB⟩ := h
    rw [Finset.sum_eq_single B]
    · exact blockMask_le_one x B w
    · exact fun C _ hCB ↦ blockMask_eq_zero_of_ne_active hx hw hCB.symm hB
    · simp
  · have hzero (B : ConsecutiveMarkBlock n) : blockMask x B w = 0 := by
      by_contra hv
      exact h ⟨B,hv⟩
    simp only [hzero,Finset.sum_const_zero,zero_le_one]

end JainFirst.NativeInterface.V2
