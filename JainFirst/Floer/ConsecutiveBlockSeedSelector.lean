module

public import JainFirst.Floer.ConsecutiveBlockCoreRegion
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Nat
import all JainFirst.Floer.ConsecutiveBlockPlateaus
import all JainFirst.Floer.ConsecutiveMarkBlockMasks

/-! A seed of arity `r` can act only in blocks with at least `r` finite marks. -/

public noncomputable section

open Set
open scoped BigOperators ContDiff

namespace JainFirst.NativeInterface.V2

variable {n : ℕ}

/-- Each index represents the gap between it and its predecessor in the block. -/
def blockGapIndices (B : ConsecutiveMarkBlock n) : Finset ℕ := Finset.Ioc B.first.val B.last.val

theorem blockGapIndices_card (B : ConsecutiveMarkBlock n) :
    (blockGapIndices B).card = B.last.val - B.first.val := by
  simp [blockGapIndices]

/-- The total evaluation of a mark by a natural index just outside the finite list. -/
def blockMarkAt (x : Fin n → ℝ) (j : ℕ) : ℝ := if h : j < n then x ⟨j,h⟩ else 0

/-- A gap divided by the block width, through a smooth bounded factor that vanishes at zero. -/
def blockGapWeight (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) (j : ℕ) : ℝ :=
  let w := blockMarkAt x j - blockMarkAt x (j-1)
  w^2 / (B.width x ^ 2 + w^2)

/-- The elementary symmetric polynomial of degree `r-1` in the interior gap factors. -/
def blockSeedSelector (r : ℕ) (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n) : ℝ :=
  ∑ s ∈ (blockGapIndices B).powersetCard (r - 1), ∏ j ∈ s, blockGapWeight x B j

theorem blockGapWeight_positive {x : Fin n → ℝ} (hx : StrictMono x) (B : ConsecutiveMarkBlock n)
    {j : ℕ} (hj : j ∈ blockGapIndices B) : 0 < blockGapWeight x B j := by
  obtain ⟨hL,hR⟩ := Finset.mem_Ioc.mp hj
  have hN : j < n := hR.trans_lt B.last.isLt
  have hPred : j-1 < n := by omega
  have hGap : 0 < x ⟨j,hN⟩ - x ⟨j-1,hPred⟩ := sub_pos.mpr (hx (by change j-1 < j; omega))
  simp only [blockGapWeight,blockMarkAt,hN,hPred,dite_true]
  exact div_pos (pow_pos hGap 2) (add_pos_of_nonneg_of_pos (sq_nonneg _) (pow_pos hGap 2))

theorem blockSeedSelector_eq_zero_of_small (r : ℕ) (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n)
    (h : (blockGapIndices B).card < r-1) : blockSeedSelector r x B = 0 := by
  rw [blockSeedSelector,Finset.powersetCard_eq_empty.mpr h,Finset.sum_empty]

theorem blockSeedSelector_proper_at_seed_arity (hn : 1 ≤ n) (x : Fin n → ℝ) (B : ConsecutiveMarkBlock n)
    (hB : B ≠ ConsecutiveMarkBlock.entire hn) : blockSeedSelector n x B = 0 := by
  apply blockSeedSelector_eq_zero_of_small
  rw [blockGapIndices_card]
  have hN := B.last.isLt
  have hPair : ¬ (B.first.val = 0 ∧ B.last.val = n-1) := by
    intro h
    apply hB
    apply Subtype.ext
    exact Prod.ext (Fin.ext h.1) (Fin.ext h.2)
  omega

theorem blockSeedSelector_entire_positive (hn : 1 ≤ n) (x : Fin n → ℝ) (hx : StrictMono x) :
    0 < blockSeedSelector n x (ConsecutiveMarkBlock.entire hn) := by
  let B := ConsecutiveMarkBlock.entire hn
  have hCard : (blockGapIndices B).card = n-1 := by
    rw [blockGapIndices_card]
    change n-1-0 = n-1
    omega
  rw [blockSeedSelector,← hCard,Finset.powersetCard_self,Finset.sum_singleton]
  exact Finset.prod_pos (fun j hj ↦ blockGapWeight_positive hx B hj)

theorem blockSeedSelector_congr (r : ℕ) (B : ConsecutiveMarkBlock n) {x y : Fin n → ℝ}
    (h : ∀ i ∈ Icc B.first B.last, x i = y i) : blockSeedSelector r x B = blockSeedSelector r y B := by
  have hWidth : B.width x = B.width y := by
    unfold ConsecutiveMarkBlock.width
    rw [h B.last ⟨B.first_le_last,le_rfl⟩,h B.first ⟨le_rfl,B.first_le_last⟩]
  unfold blockSeedSelector
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.prod_congr rfl
  intro j hj
  have hJ := Finset.mem_Ioc.mp ((Finset.mem_powersetCard.mp hs).1 hj)
  have hL : B.first.val < j := hJ.1
  have hR : j ≤ B.last.val := hJ.2
  have hN : j < n := hR.trans_lt B.last.isLt
  have hP : j-1 < n := by omega
  have he₁ := h ⟨j,hN⟩ ⟨by change B.first.val ≤ j; omega, hR⟩
  have he₂ := h ⟨j-1,hP⟩ ⟨by change B.first.val ≤ j-1; omega, by change j-1 ≤ B.last.val; omega⟩
  simp only [blockGapWeight,blockMarkAt,hN,hP,dite_true,hWidth,he₁,he₂]

theorem blockSeedSelector_affine (r : ℕ) (B : ConsecutiveMarkBlock n) (x : Fin n → ℝ)
    {a : ℝ} (ha : 0 < a) (c : ℝ) : blockSeedSelector r (fun i ↦ a*x i+c) B = blockSeedSelector r x B := by
  let y (i : Fin n) := a*x i+c
  have hW : B.width y = a*B.width x := by unfold ConsecutiveMarkBlock.width y; ring
  change blockSeedSelector r y B = blockSeedSelector r x B
  unfold blockSeedSelector
  apply Finset.sum_congr rfl
  intro s hs
  apply Finset.prod_congr rfl
  intro j hj
  obtain ⟨hL,hR⟩ := Finset.mem_Ioc.mp ((Finset.mem_powersetCard.mp hs).1 hj)
  have hN : j < n := hR.trans_lt B.last.isLt
  have hP : j-1 < n := by omega
  let q := blockMarkAt x j - blockMarkAt x (j-1)
  have hq : blockMarkAt y j - blockMarkAt y (j-1) = a*q := by
    simp only [blockMarkAt,hN,hP,dite_true,y,q]
    ring
  dsimp only [blockGapWeight,q] at hq ⊢
  rw [hq,hW,mul_pow,mul_pow,← mul_add,mul_div_mul_left _ _ (pow_ne_zero 2 ha.ne')]

/-- Adding zero gap factors and reindexing surviving ones preserves the selector exactly. -/
theorem blockSeedSelector_reindex {m : ℕ} (r : ℕ) (B : ConsecutiveMarkBlock m) (C : ConsecutiveMarkBlock n)
    (x : Fin m → ℝ) (y : Fin n → ℝ) (f : ℕ ↪ ℕ)
    (hSub : (blockGapIndices B).map f ⊆ blockGapIndices C)
    (hMatch : ∀ j ∈ blockGapIndices B, blockGapWeight y C (f j) = blockGapWeight x B j)
    (hZero : ∀ j ∈ blockGapIndices C, j ∉ (blockGapIndices B).map f → blockGapWeight y C j = 0) :
    blockSeedSelector r y C = blockSeedSelector r x B := by
  symm
  calc
    _ = ∑ s ∈ ((blockGapIndices B).map f).powersetCard (r-1), ∏ j ∈ s, blockGapWeight y C j := by
      unfold blockSeedSelector
      rw [Finset.powersetCard_map,Finset.sum_map]
      apply Finset.sum_congr rfl
      intro s hs
      change (∏ j ∈ s, blockGapWeight x B j) = ∏ j ∈ s.map f, blockGapWeight y C j
      rw [Finset.prod_map]
      apply Finset.prod_congr rfl
      intro j hj
      exact (hMatch j ((Finset.mem_powersetCard.mp hs).1 hj)).symm
    _ = _ := by
      unfold blockSeedSelector
      apply Finset.sum_subset (Finset.powersetCard_mono hSub)
      intro s hs hOutside
      obtain ⟨hsSub,hsCard⟩ := Finset.mem_powersetCard.mp hs
      by_contra hNZ
      apply hOutside
      refine Finset.mem_powersetCard.mpr ⟨?_,hsCard⟩
      intro j hj
      by_contra hjN
      exact hNZ (Finset.prod_eq_zero hj (hZero j (hsSub hj) hjN))

private theorem blockMarkAt_contDiff (j : ℕ) : ContDiff ℝ ∞ (fun x : Fin n → ℝ ↦ blockMarkAt x j) := by
  by_cases hj : j < n
  · simpa only [blockMarkAt,hj,dite_true] using (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) ⟨j,hj⟩)
  · simpa only [blockMarkAt,hj,dite_false] using (contDiff_const (c := (0 : ℝ)) :
      ContDiff ℝ ∞ (fun _ : Fin n → ℝ ↦ (0 : ℝ)))

/-- The selector is jointly smooth through all collapsed interior gaps while the width survives. -/
theorem blockSeedSelector_contDiffAt (r : ℕ) (B : ConsecutiveMarkBlock n) {x : Fin n → ℝ}
    (hW : B.width x ≠ 0) : ContDiffAt ℝ ∞ (fun y ↦ blockSeedSelector r y B) x := by
  have hWidth : ContDiff ℝ ∞ (fun y : Fin n → ℝ ↦ B.width y ^ 2) :=
    ((contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) B.last).sub
      (contDiff_apply ℝ (fun _ : Fin n ↦ ℝ) B.first)).pow 2
  have hWeight (j : ℕ) : ContDiffAt ℝ ∞ (fun y : Fin n → ℝ ↦ blockGapWeight y B j) x := by
    let g (y : Fin n → ℝ) := (blockMarkAt y j - blockMarkAt y (j-1))^2
    have hg : ContDiff ℝ ∞ g := ((blockMarkAt_contDiff j).sub (blockMarkAt_contDiff (j-1))).pow 2
    exact hg.contDiffAt.div (hWidth.add hg).contDiffAt
      (ne_of_gt (add_pos_of_pos_of_nonneg (sq_pos_of_ne_zero hW) (sq_nonneg _)))
  unfold blockSeedSelector
  apply ContDiffAt.sum
  intro s _
  exact contDiffAt_prod (fun j _ ↦ hWeight j)

end JainFirst.NativeInterface.V2
