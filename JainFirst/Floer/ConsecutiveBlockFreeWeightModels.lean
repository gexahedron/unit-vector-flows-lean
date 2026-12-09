module

public import JainFirst.Floer.ConsecutiveBlockCoreMasks
public import JainFirst.NativeInterface.V2.ConsecutiveBlockClusterSmoothModel
import all JainFirst.Floer.ConsecutiveBlockCoreMasks

/-! The product that suppresses variations on thin regions has a finite projective model. -/

public noncomputable section

open Complex Function Set
open scoped BigOperators ContDiff

namespace JainFirst.NativeInterface.V2

open ProjectiveBlock

variable {n : ℕ} {ι : Type} [Fintype ι]

/-- The free-region weight expressed using only the surviving angular block masks. -/
def projectiveBlockFreeWeight (e : ι ↪ ConsecutiveMarkBlock n) (u : Fin n → ℂ) (w : ℂ) : ℝ :=
  ∏ i : ι, (1 - projectiveBlockMask u (e i) w)

theorem projectiveBlockFreeWeight_eq (e : ι ↪ ConsecutiveMarkBlock n)
    (x : Fin n → ℝ) (w : ℂ) (hx : StrictMono x) (hw : ∀ i, w ≠ (x i : ℂ))
    (hz : ∀ B ∉ range e, blockMask x B w = 0) :
    projectiveBlockFreeWeight e (fun j ↦ realBoundaryPoint (x j)) w =
      blockFreeWeight x w := by
  classical
  unfold projectiveBlockFreeWeight blockFreeWeight
  calc
    _ = ∏ i : ι, (1 - blockMask x (e i) w) := by
      apply Finset.prod_congr rfl
      intro i _
      rw [projectiveBlockMask_real x (e i) w hx (hw (e i).first)]
    _ = _ := by
      rw [← Finset.prod_map Finset.univ e (fun B ↦ 1 - blockMask x B w)]
      apply Finset.prod_subset (Finset.subset_univ _)
      intro B _ hB
      rw [hz B (by simpa only [Finset.mem_map,Finset.mem_univ,true_and,mem_range] using hB),sub_zero]

theorem projectiveBlockFreeWeight_contDiffAt (e : ι ↪ ConsecutiveMarkBlock n)
    {p : (Fin n → ℂ) × ℂ}
    (hR : ∀ i, radialDiff p.2 (p.1 (e i).first) ≠ 0)
    (hL : ∀ i, p.1 (e i).last ≠ 1)
    (hN : ∀ i j, (e i).IsNeighbor j → p.1 (e i).first ≠ p.1 j) :
    ContDiffAt ℝ ∞ (fun q : (Fin n → ℂ) × ℂ ↦ projectiveBlockFreeWeight e q.1 q.2) p := by
  unfold projectiveBlockFreeWeight
  apply contDiffAt_prod
  intro i _
  exact contDiffAt_const.sub (projectiveBlockMask_contDiffAt (e i) (hR i) (hL i) (hN i))

theorem projectiveBlockFreeWeight_readback {m : ℕ} (e : ConsecutiveMarkBlock m ↪ ConsecutiveMarkBlock n)
    (x : Fin m → ℝ) (u : Fin n → ℂ) (w : ℂ)
    (h : ∀ B, projectiveBlockMask u (e B) w = blockMask x B w) :
    projectiveBlockFreeWeight e u w = blockFreeWeight x w := by
  unfold projectiveBlockFreeWeight blockFreeWeight
  simp only [h]

end JainFirst.NativeInterface.V2
