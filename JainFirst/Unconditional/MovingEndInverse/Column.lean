module

public import JainFirst.Unconditional.MovingEndInverse.Splice

/-! Pass the real increment through the homotopy patch alone. The parameter column is cut exactly. -/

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


variable [DecidableEq ι]

def parameterCut (p i : ι) : ℝ →L[ℝ] ℝ :=
  if i = p then ContinuousLinearMap.id ℝ ℝ else 0

omit [Fintype ι] in
theorem parameterCut_apply (p i : ι) (t : ℝ) :
    parameterCut p i t = if i = p then t else 0 := by
  by_cases h : i = p <;> simp [parameterCut,h]

omit [Fintype ι] in
theorem joint_norm (p i : ι) (A : X →L[ℝ] Y) :
    ‖A.prodMap (parameterCut p i)‖ ≤ max ‖A‖ 1 := by
  apply ContinuousLinearMap.opNorm_le_bound _ (le_trans zero_le_one (le_max_right _ _))
  intro x
  change max ‖A x.1‖ ‖parameterCut p i x.2‖ ≤ _
  apply max_le
  · exact (A.le_opNorm _).trans (mul_le_mul (le_max_left _ _) (norm_fst_le x)
      (norm_nonneg _) (le_trans zero_le_one (le_max_right _ _)))
  · have h : ‖parameterCut p i x.2‖ ≤ ‖x.2‖ := by
      rw [parameterCut_apply]
      split
      · exact le_rfl
      · exact norm_zero.trans_le (norm_nonneg _)
    exact (h.trans (norm_snd_le x)).trans
      (le_mul_of_one_le_left (norm_nonneg _) (le_max_right _ _))

theorem joint_partition (p : ι) (cut : ∀ i, X →L[ℝ] Z i) (put : ∀ i, Z i →L[ℝ] X)
    (h : (∑ i, (put i).comp (cut i)) = ContinuousLinearMap.id ℝ X) :
    (∑ i, ((put i).prodMap (parameterCut p i)).comp ((cut i).prodMap (parameterCut p i))) =
      ContinuousLinearMap.id ℝ (X × ℝ) := by
  apply ContinuousLinearMap.ext
  intro x
  rw [sum_apply]
  apply Prod.ext
  · change (ContinuousLinearMap.fst ℝ X ℝ) _ = x.1
    rw [map_sum]
    have hh : (∑ i, put i (cut i x.1)) = x.1 := by
      simpa only [sum_apply,ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply] using
        DFunLike.congr_fun h x.1
    exact hh
  · change (ContinuousLinearMap.snd ℝ X ℝ) _ = x.2
    rw [map_sum]
    change (∑ i, parameterCut p i (parameterCut p i x.2)) = x.2
    simp [parameterCut_apply]

variable {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- This comparison works in both directions. The commutator on the
joint space factors through the state projection. -/
theorem joint_defect (A : X →L[ℝ] Y) (P : ℝ →L[ℝ] Y)
    (D : U →L[ℝ] Y) (Q : ℝ →L[ℝ] Y) (cut : U →L[ℝ] X) (ρ : ℝ →L[ℝ] ℝ) (read : Y →L[ℝ] Y)
    (hc : P.comp ρ = read.comp Q) :
    ‖(A.coprod P).comp (cut.prodMap ρ) - read.comp (D.coprod Q)‖ ≤
      ‖A.comp cut - read.comp D‖ := by
  let E := A.comp cut - read.comp D
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  rintro ⟨x,t⟩
  have he : P (ρ t) = read (Q t) := DFunLike.congr_fun hc t
  change ‖(A (cut x) + P (ρ t)) - read (D x + Q t)‖ ≤ _
  rw [map_add,he,add_sub_add_right_eq_sub]
  exact (E.le_opNorm x).trans
    (mul_le_mul_of_nonneg_left (norm_fst_le (x,t)) (norm_nonneg _))

end JainFirst.Unconditional.MovingEndInverse
