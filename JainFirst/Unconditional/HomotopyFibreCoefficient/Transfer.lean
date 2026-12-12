module

public import JainFirst.Unconditional.HomotopyFibreCoefficient.Matrix
public import JainFirst.Unconditional.HomotopyFibreCoefficient.Profiles

/-!
# Transport along the same fibre

If the background changes but the two finite formulas agree for all
small displacements, their radial matrices agree, including the column
for the increment. Only a fibre derivative occurs here.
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

variable {J : Type} [NormedAddCommGroup J] [NormedSpace ℝ J]

theorem vertical_eq_slice {b : F × X → Y} {k : F} {x : X}
    (h : ContDiffAt ℝ ∞ b (k,x)) :
    vertical b (k,x) = fderiv ℝ (fun y ↦ b (k,y)) x :=
  ((h.differentiableAt (by simp)).hasFDerivAt.comp x
    (hasFDerivAt_prodMk_right k x)).fderiv.symm

/-- Equality of the compressed and physical matrices follows from the
actual formulas in the displacement variable, even at nonzero offset. -/
theorem matrix_eq_of_slice
    {A : F × X → J →L[ℝ] Y} {b : F × X → Y} {k k' : F}
    (hb : ∀ x ∈ closedBall (0 : X) r, ContDiffAt ℝ ∞ b (k,x))
    (hb' : ∀ x ∈ closedBall (0 : X) r, ContDiffAt ℝ ∞ b (k',x))
    (h : ∀ x ∈ closedBall (0 : X) r,
      (fun y ↦ b (k,y)) =ᶠ[𝓝 x] fun y ↦ b (k',y))
    {x : X} (hx : x ∈ closedBall (0 : X) r) (ha : A (k,x) = A (k',x)) :
    matrix A b k x = matrix A b k' x := by
  have he : radial b k x = radial b k' x := by
    refine intervalIntegral.integral_congr ?_
    intro t ht
    rw [uIcc_of_le zero_le_one] at ht
    have hm := radial_mem hx ht
    change vertical b (k,t • x) = vertical b (k',t • x)
    rw [vertical_eq_slice (hb _ hm),vertical_eq_slice (hb' _ hm)]
    exact (h _ hm).fderiv_eq
  rw [matrix,matrix,ha,he]

/-- Include the constant identity column multiplying the longitudinal
derivative in the Floer equation. -/
def fullMatrix (A : F × X → J →L[ℝ] Y) (b : F × X → Y) (k : F) (x : X) :
    Y × (J × X) →L[ℝ] Y :=
  (ContinuousLinearMap.id ℝ Y).coprod (matrix A b k x)

theorem fullMatrix_sub_le
    (A : F × X → J →L[ℝ] Y) (b : F × X → Y) (k : F) (x y : X) :
    ‖fullMatrix A b k x - fullMatrix A b k y‖ ≤ ‖matrix A b k x - matrix A b k y‖ := by
  apply ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _)
  intro z
  change ‖(z.1 + matrix A b k x z.2) - (z.1 + matrix A b k y z.2)‖ ≤ _
  rw [add_sub_add_left_eq_sub]
  exact ((matrix A b k x - matrix A b k y).le_opNorm z.2).trans
    (mul_le_mul_of_nonneg_left (norm_snd_le z) (norm_nonneg _))

theorem fullMatrix_formula [CompleteSpace Y] (A : F × X → J →L[ℝ] Y) {b : F × X → Y}
    (hb : ∀ a ∈ K ×ˢ closedBall (0 : X) r, ContDiffAt ℝ ∞ b a)
    {k : F} (hk : k ∈ K) {x : X} (hx : x ∈ closedBall (0 : X) r)
    (ds : Y) (dt : J) (w : ℝ) :
    w • (ds + (A (k,x) dt + b (k,x))) =
      w • b (k,0) + fullMatrix A b k x (w • (ds,dt,x)) := by
  rw [smul_add,weighted_formula A hb hk hx dt w,add_left_comm]
  rfl

end JainFirst.Unconditional.HomotopyFibreCoefficient
