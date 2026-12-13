module

public import JainFirst.Unconditional.MovingEndInverse.Local
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Splice

/-! Two-sided splicing on the physical slice for a fixed equation. A forward estimate gives a right inverse and the reverse estimate proves injectivity. -/

@[expose] public noncomputable section

open Filter Function Set
open scoped BigOperators Topology

namespace JainFirst.Unconditional.FixedContinuationInverse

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
  JainFirst.Unconditional.MovingEndInverse

theorem splice_fixed [CompleteSpace Y]
    (phase : X →L[ℝ] ℝ) (D : X →L[ℝ] Y) (A : ∀ i, Z i →L[ℝ] Y)
    (I : ∀ i, Y →L[ℝ] Z i)
    (cut : ∀ i, X →L[ℝ] Z i) (put : ∀ i, Z i →L[ℝ] X)
    (read write : ι → Y →L[ℝ] Y)
    (hR : ∀ i, (A i).comp (I i) = ContinuousLinearMap.id ℝ Y)
    (hL : ∀ i (x : X), phase x = 0 → I i (A i (cut i x)) = cut i x)
    (hphase : ∀ i y, phase (put i (I i y)) = 0)
    (hx : (∑ i, (put i).comp (cut i)) = ContinuousLinearMap.id ℝ X)
    (hy : (∑ i, (write i).comp (read i)) = ContinuousLinearMap.id ℝ Y)
    {ε : ℝ}
    (hF : ∀ i, ‖D.comp (put i) - (write i).comp (A i)‖ ≤ ε)
    (hB : ∀ i, ‖(A i).comp (cut i) - (read i).comp D‖ ≤ ε)
    (hFront : (∑ i, ε * (‖I i‖ * ‖read i‖)) ≤ 1 / 2)
    (hBack : (∑ i, ‖put i‖ * (‖I i‖ * ε)) ≤ 1 / 2) :
    ∃ e : phase.ker ≃L[ℝ] Y,
      e.toContinuousLinearMap = D.comp phase.ker.subtypeL ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ 2 * ∑ i, ‖put i‖ * (‖I i‖ * ‖read i‖) := by
  let Q := finiteSplice put I read
  have hp (y : Y) : phase (Q y) = 0 := by
    change phase ((∑ i, (put i).comp ((I i).comp (read i))) y) = 0
    rw [sum_apply,map_sum]
    exact Finset.sum_eq_zero fun i _ ↦ hphase i _
  have hr : ‖D.comp Q - ContinuousLinearMap.id ℝ Y‖ ≤ 1 / 2 :=
    (norm_finiteSplice_defect_le D A put read write I hR hy (fun _ ↦ ε) hF).trans hFront
  have hl (x : X) (h : phase x = 0) : ‖Q (D x) - x‖ ≤ 1 / 2 * ‖x‖ := by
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
  let L := D.comp phase.ker.subtypeL
  let S := Q.codRestrict phase.ker hp
  have hS : ‖S‖ ≤ ‖Q‖ :=
    S.opNorm_le_bound (norm_nonneg Q) fun y ↦ Q.le_opNorm y
  have hcomp : L.comp S = D.comp Q := rfl
  obtain ⟨U,hU,hBound⟩ := JainFirst.StripGluing.exists_rightInverse_of_approx_half L S
    (by rwa [hcomp])
  have hi : Injective L := by
    intro x y heq
    have hz : L (x-y) = 0 := by rw [map_sub,heq,sub_self]
    have h := hl (x-y).val (x-y).property
    change ‖Q (L (x-y)) - (x-y).val‖ ≤ 1 / 2 * ‖(x-y).val‖ at h
    rw [hz,map_zero,zero_sub,norm_neg] at h
    change ‖x-y‖ ≤ 1 / 2 * ‖x-y‖ at h
    exact sub_eq_zero.mp (norm_eq_zero.mp (by linarith [norm_nonneg (x-y)]))
  have hU' (y : Y) : L (U y) = y := DFunLike.congr_fun hU y
  let e := ContinuousLinearEquiv.equivOfInverse L U (fun x ↦ hi (hU' (L x))) hU'
  exact ⟨e,rfl,hBound.trans (mul_le_mul_of_nonneg_left
    (hS.trans (norm_finiteSplice_le put I read)) (by norm_num))⟩

/-- The state part of each local recovery is sufficient. There is no parameter
in the fixed equation and the loss bound is independent of the neck. -/
theorem patch_fixed [CompleteSpace Y]
    (phase : X →L[ℝ] ℝ) (D : X →L[ℝ] Y) (A : ∀ i, Z i →L[ℝ] Y)
    (cut : ∀ i, X →L[ℝ] Z i) (put : ∀ i, Z i →L[ℝ] X)
    (read write : ι → Y →L[ℝ] Y)
    (hx : (∑ i, (put i).comp (cut i)) = ContinuousLinearMap.id ℝ X)
    (hy : (∑ i, (write i).comp (read i)) = ContinuousLinearMap.id ℝ Y)
    {K ε : ℝ} (hK : 0 ≤ K) (hε : 0 ≤ ε)
    (hb : ∀ i, ‖put i‖ ≤ K ∧ ‖read i‖ ≤ K)
    (hF : ∀ i, ‖D.comp (put i) - (write i).comp (A i)‖ ≤ ε)
    (hB : ∀ i, ‖(A i).comp (cut i) - (read i).comp D‖ ≤ ε)
    (b : ι → ℝ)
    (hL : ∀ i, LocalRecovery (A i) 0 0 phase (put i) (cut i) (b i))
    (hsmall : ε * (∑ i, b i * K) ≤ 1 / 2) :
    ∃ e : phase.ker ≃L[ℝ] Y,
      e.toContinuousLinearMap = D.comp phase.ker.subtypeL ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ 2 * (K * (∑ i, b i * K)) := by
  choose S hS hR hZ hRec using hL
  let I := fun i ↦ (ContinuousLinearMap.fst ℝ (Z i) ℝ).comp (S i)
  have hi (i) : ‖I i‖ ≤ b i := by
    refine le_trans ?_ (hS i)
    exact ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun y ↦
      (norm_fst_le (S i y)).trans ((S i).le_opNorm y)
  have hr (i) : (A i).comp (I i) = ContinuousLinearMap.id ℝ Y := by
    apply ContinuousLinearMap.ext
    intro y
    have H := DFunLike.congr_fun (hR i) y
    change A i (I i y) + 0 = y at H
    exact (add_zero _).symm.trans H
  have hl (i) (x : X) (h : phase x = 0) : I i (A i (cut i x)) = cut i x := by
    have H := congrArg Prod.fst (hRec i x 0 h)
    change I i (A i (cut i x) + 0) = cut i x at H
    rwa [add_zero] at H
  have hn (i) := (norm_nonneg _).trans (hi i)
  have hd (i) : ‖I i‖ * ‖read i‖ ≤ b i * K :=
    mul_le_mul (hi i) (hb i).2 (norm_nonneg _) (hn i)
  have hf : (∑ i, ε * (‖I i‖ * ‖read i‖)) ≤ 1 / 2 := by
    rw [← Finset.mul_sum]
    exact (mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ hd i) hε).trans hsmall
  have hh : (∑ i, ‖put i‖ * (‖I i‖ * ε)) ≤ 1 / 2 := by
    refine le_trans ?_ hsmall
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    refine le_trans (mul_le_mul (hb i).1 (mul_le_mul_of_nonneg_right (hi i) hε)
      (mul_nonneg (norm_nonneg _) hε) hK) ?_
    exact le_of_eq (by ring)
  obtain ⟨e,he,h⟩ := splice_fixed phase D A I cut put read write hr hl hZ hx hy hF hB hf hh
  refine ⟨e,he,h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul (hb i).1 (hd i)
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hK

end JainFirst.Unconditional.FixedContinuationInverse
