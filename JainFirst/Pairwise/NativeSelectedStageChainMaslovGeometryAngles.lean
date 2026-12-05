module

public import JainFirst.Pairwise.TrineSpatialCappedPhaseClass

/-!
# The actual chain winding defect and horizontal determinant angles

The full vertical coefficient paths cancel on a matched chain. This leaves
the genuine source-minus-chain winding, with no premise that this defect
vanishes and no Fredholm index in the hypotheses.
-/

@[expose] public noncomputable section

open AlgebraicTopology Bundle CategoryTheory TauCeti
open scoped BigOperators unitInterval

namespace JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry

open TrineThomChain

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

local notation "Q" => squareBoundaryPair
variable {X : TopCat.{0}} {κ : Type} (C : VectorBundleCore ℂ X ℂ κ)
local notation "T" => thomPair ℂ C.Fiber

/-- The nonzero closed defect is retained explicitly when the actual full
end paths telescope. -/
theorem framedSquareChain_windingDefect_eq_horizontalAngleDefect {N : ℕ}
    (f : Q ⟶ T) (g : Fin (N + 1) → (Q ⟶ T))
    (v : C(I × I, C.TotalSpace)) (w : Fin (N + 1) → C(I × I, C.TotalSpace))
    (hv : ∀ q, (v q).2 ≠ 0) (hw : ∀ i q, (w i q).2 ≠ 0)
    (hp : ∀ q, (TopPair.Hom.fst f q).proj = (v q).proj)
    (hq : ∀ i q, (TopPair.Hom.fst (g i) q).proj = (w i q).proj)
    (hfl : ∀ t, TopPair.Hom.fst f (0, t) = TopPair.Hom.fst (g 0) (0, t))
    (hfr : ∀ t, TopPair.Hom.fst f (1, t) = TopPair.Hom.fst (g (Fin.last N)) (1, t))
    (hfm : ∀ i : Fin N, ∀ t, TopPair.Hom.fst (g i.castSucc) (1, t) =
      TopPair.Hom.fst (g i.succ) (0, t))
    (hvl : ∀ t, v (0, t) = w 0 (0, t))
    (hvr : ∀ t, v (1, t) = w (Fin.last N) (1, t))
    (hvm : ∀ i : Fin N, ∀ t, w i.castSucc (1, t) = w i.succ (0, t)) :
    ((complexLineSectionWinding f orientedSquareRelativeClass -
        ∑ i, complexLineSectionWinding (g i) orientedSquareRelativeClass : ℤ) : ℝ) * (2 * Real.pi) =
      framedSquareHorizontalAngle C f v hv hp -
        ∑ i, framedSquareHorizontalAngle C (g i) (w i) (hw i) (hq i) := by
  let l (i : Fin (N + 1)) := circlePathAngle (framedSquareEndPhase C (g i) (w i) (hw i) (hq i) false)
  let r (i : Fin (N + 1)) := circlePathAngle (framedSquareEndPhase C (g i) (w i) (hw i) (hq i) true)
  have hl := congrArg circlePathAngle
    (framedSquareEndPhase_eq C f (g 0) v (w 0) hv (hw 0) hp (hq 0) false false hfl hvl)
  have hr := congrArg circlePathAngle
    (framedSquareEndPhase_eq C f (g (Fin.last N)) v (w (Fin.last N)) hv (hw (Fin.last N))
      hp (hq (Fin.last N)) true true hfr hvr)
  have hm (i : Fin N) : r i.castSucc = l i.succ := congrArg circlePathAngle
    (framedSquareEndPhase_eq C (g i.castSucc) (g i.succ) (w i.castSucc) (w i.succ)
      (hw i.castSucc) (hw i.succ) (hq i.castSucc) (hq i.succ) true false (hfm i) (hvm i))
  have he : (∑ i, (r i - l i)) =
      circlePathAngle (framedSquareEndPhase C f v hv hp true) -
        circlePathAngle (framedSquareEndPhase C f v hv hp false) := by
    rw [sum_end_differences l r hm]
    exact congrArg₂ (· - ·) hr.symm hl.symm
  have hsum : ((∑ i, complexLineSectionWinding (g i) orientedSquareRelativeClass : ℤ) : ℝ) * (2 * Real.pi) =
      (∑ i, framedSquareHorizontalAngle C (g i) (w i) (hw i) (hq i)) +
        (circlePathAngle (framedSquareEndPhase C f v hv hp true) -
          circlePathAngle (framedSquareEndPhase C f v hv hp false)) := by
    rw [Int.cast_sum, Finset.sum_mul]
    calc
      (∑ i, (complexLineSectionWinding (g i) orientedSquareRelativeClass : ℝ) * (2 * Real.pi)) =
          ∑ i, (framedSquareHorizontalAngle C (g i) (w i) (hw i) (hq i) + (r i - l i)) :=
        Finset.sum_congr rfl fun i _ ↦ complexLineSectionWinding_framedSquare_angles C (g i) (w i) (hw i) (hq i)
      _ = _ := by rw [Finset.sum_add_distrib, he]
  have hsource := complexLineSectionWinding_framedSquare_angles C f v hv hp
  rw [Int.cast_sub, sub_mul]
  linarith


end JainFirst.Pairwise.NativeSelectedStageChainMaslovGeometry
