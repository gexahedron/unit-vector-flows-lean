module

public import JainFirst.Unconditional.HomotopyFibreCoefficient.Transfer
import Mathlib.Tactic.Linarith

/-!
# One bound for the unbounded neck and source

The parameter used in the estimate is fixed. Scalar multiples appear
only in the compact set used to bound the same local formulas. The
conclusion tests the original fibre, including its increment column.
-/

@[expose] public noncomputable section

open Filter Function Metric MeasureTheory Set
open scoped ContDiff Interval Topology

namespace JainFirst.Unconditional.HomotopyFibreCoefficient

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {F X Y : Type}
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {K : Set F} {r : ℝ}

variable {C J : Type} [NormedAddCommGroup C] [NormedSpace ℝ C]
  [NormedAddCommGroup J] [NormedSpace ℝ J]

local notation "Base" => ℝ × ℝ × C × F
local notation "Val" => X × ℝ

omit [NormedSpace ℝ X] in
theorem increment_mem {v : X × ℝ} (hv : v ∈ closedBall (0 : X × ℝ) 1) :
    v.2 ∈ Icc (-1 : ℝ) 1 :=
  abs_le.mp (by simpa only [Real.norm_eq_abs] using
    (norm_snd_le v).trans (mem_closedBall_zero_iff.mp hv))

/-- The two equalities in the compression hypothesis concern only
the original principal and zeroth formulas, before any differentiation. -/
theorem uniform_all_necks [ProperSpace X] (hK : IsCompact K)
    (A : (ℝ × ℝ × C × F) × (X × ℝ) → J →L[ℝ] Y)
    (b : (ℝ × ℝ × C × F) × (X × ℝ) → Y)
    (hA : ∀ a : Base × Val, a.1.2.2.2 ∈ K → a.2 ∈ closedBall 0 r → ContDiffAt ℝ ∞ A a)
    (hb : ∀ a : Base × Val, a.1.2.2.2 ∈ K → a.2 ∈ closedBall 0 r → ContDiffAt ℝ ∞ b a)
    (c : C)
    (he : ∀ {T s U z : ℝ}, Represents T s U z → ∀ k ∈ K, ∀ v : Val, v.2 ∈ Icc (-1 : ℝ) 1 →
      let d := Real.exp (U-T) • c
      A ((T,s,c,k),v) = A ((U,z,d,k),v) ∧ b ((T,s,c,k),v) = b ((U,z,d,k),v))
    (hr : r < 1) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ T : ℝ, 0 ≤ T → ∀ s : ℝ, ∀ k ∈ K,
      ∀ v ∈ closedBall (0 : Val) r, ∀ w ∈ closedBall (0 : Val) r,
        ‖fullMatrix A b (T,s,c,k) v - fullMatrix A b (T,s,c,k) w‖ ≤ L * ‖v-w‖ := by
  let seg := (fun t : ℝ ↦ t • c) '' Icc (0 : ℝ) 1
  let bg : Set Base := Icc (0 : ℝ) 8 ×ˢ Icc (-11 : ℝ) 11 ×ˢ seg ×ˢ K
  have hs : IsCompact seg := isCompact_Icc.image (continuous_id.smul continuous_const)
  have hc : IsCompact bg := isCompact_Icc.prod (isCompact_Icc.prod (hs.prod hK))
  obtain ⟨L,hL,h⟩ := uniform_matrix hc (r := r) (A := A) (b := b)
    (fun a ha ↦ hA a ha.1.2.2.2 ha.2) (fun a ha ↦ hb a ha.1.2.2.2 ha.2)
  refine ⟨L,hL,?_⟩
  intro T hT s k hk v hv w hw
  obtain ⟨U,hU,z,hz,hrep⟩ := exists_representative hT s
  let d := Real.exp (U-T) • c
  have hd : d ∈ seg :=
    ⟨_,⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (sub_nonpos.mpr hrep.1)⟩,rfl⟩
  have hbg : (U,z,d,k) ∈ bg := ⟨hU,hz,hd,hk⟩
  have hsame (x : Val) (hx : x ∈ closedBall (0 : Val) r) :
      matrix A b (T,s,c,k) x = matrix A b (U,z,d,k) x := by
    refine matrix_eq_of_slice (r := r) (fun y hy ↦ hb _ hk hy) (fun y hy ↦ hb _ hk hy)
      ?_ hx (he hrep k hk x (increment_mem (closedBall_subset_closedBall hr.le hx))).1
    intro y hy
    filter_upwards [isOpen_ball.mem_nhds (closedBall_subset_ball hr hy)] with a ha
    exact (he hrep k hk a (increment_mem (ball_subset_closedBall ha))).2
  refine (fullMatrix_sub_le A b _ _ _).trans ?_
  rw [hsame v hv,hsame w hw]
  exact h _ hbg v hv w hw

end JainFirst.Unconditional.HomotopyFibreCoefficient
