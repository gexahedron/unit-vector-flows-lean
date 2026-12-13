module

public import JainFirst.Unconditional.MovingEndInverse.Column

/-! The parameter increment belongs to one component. The exact column identities leave only state commutators. -/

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


variable [DecidableEq ι] [CompleteSpace Y]

/-- Every local equation can receive a scalar. Only the homotopy
component has a nonzero parameter column. Each right inverse returns
the computed increment, zero on the two other components. -/
structure Components (Z : ι → Type) [∀ i, NormedAddCommGroup (Z i)] [∀ i, NormedSpace ℝ (Z i)]
    (Y : Type) [NormedAddCommGroup Y] [NormedSpace ℝ Y] where
  parameter : ι
  D : ∀ i, Z i →L[ℝ] Y
  column : ι → ℝ →L[ℝ] Y
  solve : ∀ i, Y →L[ℝ] Z i × ℝ
  right : ∀ i, ((D i).coprod (column i)).comp (solve i) = ContinuousLinearMap.id ℝ Y

variable (L : Components Z Y)

/-- The support and trace identities refer to the unmodified physical
phase. The two small commutators concern only the state. -/
structure JointCuts (L : Components Z Y) (phase : X →L[ℝ] ℝ)
    (D : X →L[ℝ] Y) (P : ℝ →L[ℝ] Y) (B ε : ℝ) where
  cut : ∀ i, X →L[ℝ] Z i
  put : ∀ i, Z i →L[ℝ] X
  read : ι → Y →L[ℝ] Y
  write : ι → Y →L[ℝ] Y
  partition : (∑ i, (put i).comp (cut i)) = ContinuousLinearMap.id ℝ X
  partition_target : (∑ i, (write i).comp (read i)) = ContinuousLinearMap.id ℝ Y
  bound : ∀ i, ‖put i‖ ≤ B ∧ ‖read i‖ ≤ B
  parameter_put : ∀ i, P.comp (parameterCut L.parameter i) = (write i).comp (L.column i)
  parameter_cut : ∀ i, (L.column i).comp (parameterCut L.parameter i) = (read i).comp P
  phase_put : ∀ i y, phase (put i (L.solve i y).1) = 0
  recovery : ∀ i x t, phase x = 0 →
    L.solve i (L.D i (cut i x) + L.column i (parameterCut L.parameter i t)) =
      (cut i x, parameterCut L.parameter i t)
  forward : ∀ i, ‖D.comp (put i) - (write i).comp (L.D i)‖ ≤ ε
  reverse : ∀ i, ‖(L.D i).comp (cut i) - (read i).comp D‖ ≤ ε

def Components.budget (B : ℝ) : ℝ := ∑ i, ‖L.solve i‖ * B

theorem at_one_length (phase : X →L[ℝ] ℝ) (D : X →L[ℝ] Y) (P : ℝ →L[ℝ] Y)
    {B ε : ℝ} (C : JointCuts L phase D P B ε) (hB : 1 ≤ B) (hε : 0 ≤ ε)
    (hsmall : ε * L.budget B ≤ 1 / 2) :
    ∃ e : (phase.ker × ℝ) ≃L[ℝ] Y,
      e.toContinuousLinearMap = (D.coprod P).comp (sliceInclusion phase) ∧
      ‖e.symm.toContinuousLinearMap‖ ≤ 2 * (B * L.budget B) := by
  let ρ := parameterCut L.parameter
  let put := fun i ↦ (C.put i).prodMap (ρ i)
  let cut := fun i ↦ (C.cut i).prodMap (ρ i)
  have hput (i) : ‖put i‖ ≤ B :=
    (joint_norm _ _ _).trans (max_le (C.bound i).1 hB)
  have hF : (∑ i, ε * (‖L.solve i‖ * ‖C.read i‖)) ≤ 1 / 2 := by
    refine le_trans ?_ hsmall
    rw [← Finset.mul_sum]
    exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦
      mul_le_mul_of_nonneg_left (C.bound i).2 (norm_nonneg _)) hε
  have hR : (∑ i, ‖put i‖ * (‖L.solve i‖ * ε)) ≤ 1 / 2 := by
    refine le_trans ?_ hsmall
    rw [Components.budget, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    refine (mul_le_mul_of_nonneg_right (hput i) (mul_nonneg (norm_nonneg _) hε)).trans_eq ?_
    ring
  obtain ⟨e,he,h⟩ := splice_joint phase (D.coprod P)
    (fun i ↦ (L.D i).coprod (L.column i)) L.solve cut put C.read C.write
    L.right (fun i x hx ↦ C.recovery i x.1 x.2 hx) C.phase_put
    (joint_partition _ C.cut C.put C.partition) C.partition_target
    (fun i ↦ (joint_defect D P _ _ _ _ _ (C.parameter_put i)).trans (C.forward i))
    (fun i ↦ (joint_defect _ _ D P _ _ _ (C.parameter_cut i)).trans (C.reverse i)) hF hR
  refine ⟨e,he,h.trans (mul_le_mul_of_nonneg_left ?_ (by norm_num))⟩
  rw [Components.budget,Finset.mul_sum]
  exact Finset.sum_le_sum fun i _ ↦ mul_le_mul (hput i)
    (mul_le_mul_of_nonneg_left (C.bound i).2 (norm_nonneg _))
    (mul_nonneg (norm_nonneg _) (norm_nonneg _)) (zero_le_one.trans hB)

end JainFirst.Unconditional.MovingEndInverse
