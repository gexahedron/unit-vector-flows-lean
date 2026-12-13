module

public import JainFirst.Unconditional.MovingEndInverse.Slice
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Splice

/-! Patch the joint equation on a physical phase slice. Only recovery of the cut inputs is needed. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped BigOperators Topology

namespace JainFirst.Unconditional.MovingEndInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3600000
set_option maxRecDepth 4096

variable {X Y : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

variable {ι : Type} [Fintype ι] {Z : ι → Type}
  [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]

open JainFirst.Unconditional.ContinuationBreakingSlicedInverse

theorem splice_joint [CompleteSpace Y]
    (phase : X →L[ℝ] ℝ) (D : X × ℝ →L[ℝ] Y) (A : ∀ i, Z i →L[ℝ] Y)
    (I : ∀ i, Y →L[ℝ] Z i)
    (cut : ∀ i, X × ℝ →L[ℝ] Z i) (put : ∀ i, Z i →L[ℝ] X × ℝ)
    (read write : ι → Y →L[ℝ] Y)
    (hR : ∀ i, (A i).comp (I i) = ContinuousLinearMap.id ℝ Y)
    (hL : ∀ i (x : X × ℝ), phase x.1 = 0 → I i (A i (cut i x)) = cut i x)
    (hphase : ∀ i y, phase (put i (I i y)).1 = 0)
    (hx : (∑ i, (put i).comp (cut i)) = ContinuousLinearMap.id ℝ (X × ℝ))
    (hy : (∑ i, (write i).comp (read i)) = ContinuousLinearMap.id ℝ Y)
    {ε : ℝ}
    (hF : ∀ i, ‖D.comp (put i) - (write i).comp (A i)‖ ≤ ε)
    (hB : ∀ i, ‖(A i).comp (cut i) - (read i).comp D‖ ≤ ε)
    (hFront : (∑ i, ε * (‖I i‖ * ‖read i‖)) ≤ 1 / 2)
    (hBack : (∑ i, ‖put i‖ * (‖I i‖ * ε)) ≤ 1 / 2) :
    ∃ e : (phase.ker × ℝ) ≃L[ℝ] Y,
      e.toContinuousLinearMap = D.comp (sliceInclusion phase) ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ 2 * ∑ i, ‖put i‖ * (‖I i‖ * ‖read i‖) := by
  let Q := finiteSplice put I read
  have hp (y : Y) : phase (Q y).1 = 0 := by
    let l := phase.comp (ContinuousLinearMap.fst ℝ X ℝ)
    change l ((∑ i, (put i).comp ((I i).comp (read i))) y) = 0
    rw [sum_apply,map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ hphase i _
  have hr : ‖D.comp Q - ContinuousLinearMap.id ℝ Y‖ ≤ 1 / 2 :=
    (norm_finiteSplice_defect_le D A put read write I hR hy (fun _ ↦ ε) hF).trans hFront
  have hl (x : X × ℝ) (h : phase x.1 = 0) : ‖Q (D x) - x‖ ≤ 1 / 2 * ‖x‖ := by
    let R (i : ι) := (A i).comp (cut i) - (read i).comp D
    have H : x - Q (D x) = ∑ i, put i (I i (R i x)) := by
      have hsum : (∑ i, put i (cut i x)) = x := by
        simpa only [sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
          using DFunLike.congr_fun hx x
      have he : Q (D x) = ∑ i, put i (I i (read i (D x))) :=
        by simp only [Q,finiteSplice,sum_apply,ContinuousLinearMap.comp_apply]
      rw [he]
      conv_lhs => lhs; rw [← hsum]
      rw [← Finset.sum_sub_distrib]
      apply Finset.sum_congr rfl
      intro i _
      simp only [R,sub_apply,ContinuousLinearMap.comp_apply,map_sub,hL i x h]
    rw [norm_sub_rev,H]
    refine le_trans (norm_sum_le _ _) (le_trans ?_ (mul_le_mul_of_nonneg_right hBack (norm_nonneg _)))
    rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    have hi := ((R i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (hB i) (norm_nonneg x))
    rw [mul_assoc,mul_assoc]
    exact ((put i).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      (((I i).le_opNorm _).trans (mul_le_mul_of_nonneg_left hi (norm_nonneg _))) (norm_nonneg _))
  obtain ⟨e,he,hb⟩ := inverse_on_physical_slice phase D Q hp hr hl
  exact ⟨e,he,hb.trans (mul_le_mul_of_nonneg_left (norm_finiteSplice_le put I read) (by norm_num))⟩

end JainFirst.Unconditional.MovingEndInverse
