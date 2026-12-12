module

public import JainFirst.Unconditional.HomotopyFibreCoefficient.Radial

/-!
# The coefficient of the entire first jet

The principal columns act on the two derivative entries. The averaged
column acts on the state value and the increment. Keeping the column
in the operator norm makes the estimate independent of the jet size.
-/

@[expose] public noncomputable section

open Function Metric MeasureTheory Set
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

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

/-- Matrix in the radial first-jet formula, with the two sets of
columns written as a single linear operator. -/
def matrix (A : F × X → J →L[ℝ] Y) (b : F × X → Y) (k : F) (x : X) : J × X →L[ℝ] Y :=
  (A (k,x)).coprod (radial b k x)

/-- Exact affine-jet formula. The same scalar multiplies the first
derivatives and the point values, in particular for the strip weight. -/
theorem weighted_formula [CompleteSpace Y] (A : F × X → J →L[ℝ] Y) {b : F × X → Y}
    (hb : ∀ a ∈ K ×ˢ closedBall (0 : X) r, ContDiffAt ℝ ∞ b a)
    {k : F} (hk : k ∈ K) {x : X} (hx : x ∈ closedBall (0 : X) r) (j : J) (w : ℝ) :
    w • (A (k,x) j + b (k,x)) =
      w • b (k,0) + matrix A b k x (w • (j,x)) := by
  rw [map_smul, ← smul_add]
  congr 1
  change _ = b (k,0) + (A (k,x) j + radial b k x x)
  rw [radial_apply hb hk hx, add_left_comm, add_sub_cancel]

private theorem coprod_difference {P P' : J →L[ℝ] Y} {Q Q' : X →L[ℝ] Y} :
    ‖P.coprod Q - P'.coprod Q'‖ ≤ ‖P - P'‖ + ‖Q - Q'‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (add_nonneg (norm_nonneg _) (norm_nonneg _))
  intro z
  have he : (P.coprod Q - P'.coprod Q') z = (P - P') z.1 + (Q - Q') z.2 :=
    add_sub_add_comm (P z.1) (Q z.2) (P' z.1) (Q' z.2)
  rw [he, add_mul]
  exact (norm_add_le _ _).trans (add_le_add
    (((P - P').le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_fst_le z) (norm_nonneg _)))
    (((Q - Q').le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_snd_le z) (norm_nonneg _))))

/-- Uniform two-point estimate on the whole closed fibre ball. -/
theorem uniform_matrix [ProperSpace X] (hK : IsCompact K)
    {A : F × X → J →L[ℝ] Y} {b : F × X → Y}
    (hA : ∀ a ∈ K ×ˢ closedBall (0 : X) r, ContDiffAt ℝ ∞ A a)
    (hb : ∀ a ∈ K ×ˢ closedBall (0 : X) r, ContDiffAt ℝ ∞ b a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k ∈ K, ∀ x ∈ closedBall (0 : X) r, ∀ y ∈ closedBall (0 : X) r,
      ‖matrix A b k x - matrix A b k y‖ ≤ C * ‖x - y‖ := by
  obtain ⟨L,hL,hP⟩ := uniform_fibre hK hA
  obtain ⟨M,hM,hQ⟩ := uniform_radial hb hK
  refine ⟨L+M,add_nonneg hL hM,?_⟩
  intro k hk x hx y hy
  rw [add_mul]
  exact coprod_difference.trans (add_le_add (hP k hk x hx y hy) (hQ k hk x hx y hy))

end JainFirst.Unconditional.HomotopyFibreCoefficient
