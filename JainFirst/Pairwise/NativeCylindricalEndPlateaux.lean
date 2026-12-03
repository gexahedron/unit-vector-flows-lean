module

public import JainFirst.Pairwise.GraphCutoff
public import JainFirst.Pairwise.HorizontalPlanarCaps

/-! Explicit disjoint plateau neighborhoods of the three literal cylindrical
heights. These cutoffs are constructed, rather than supplied extension data. -/

@[expose] public noncomputable section

open Set TauCeti
open scoped ContDiff

namespace JainFirst.Pairwise

open GraphTrace

set_option autoImplicit false

/-- Outgoing, incoming torus, incoming antidiagonal, in that order. -/
def nativeCylindricalEndHeight (c : ℝ) : Fin 3 → ℝ := ![-4 * c, 0, 8 * c]

theorem nativeCylindricalEndHeight_separated {c : ℝ} (hc : 0 < c)
    (i j : Fin 3) (hij : i ≠ j) :
    4 * c ≤ |nativeCylindricalEndHeight c i - nativeCylindricalEndHeight c j| := by
  have habs : c ≤ |c| := le_abs_self c
  fin_cases i <;> fin_cases j <;> try contradiction
  all_goals norm_num [nativeCylindricalEndHeight]
  all_goals first
    | linarith
    | (rw [abs_of_nonneg (by linarith)]; linarith)
    | (rw [abs_of_nonpos (by linarith)]; linarith)

/-- One on the half collar, zero outside the full collar. -/
def nativeCylindricalEndPlateau (c : ℝ) (i : Fin 3) (y : ℝ) : ℝ :=
  1 - collarCutoff c (y - nativeCylindricalEndHeight c i)

theorem nativeCylindricalEndPlateau_bounds (c : ℝ) (i : Fin 3) (y : ℝ) :
    0 ≤ nativeCylindricalEndPlateau c i y ∧ nativeCylindricalEndPlateau c i y ≤ 1 := by
  exact ⟨sub_nonneg.mpr (collarCutoff_le_one _ _),
    sub_le_self _ (collarCutoff_nonneg _ _)⟩

theorem contDiff_nativeCylindricalEndPlateau (c : ℝ) (i : Fin 3) :
    ContDiff ℝ ∞ (nativeCylindricalEndPlateau c i) :=
  contDiff_const.sub ((contDiff_collarCutoff c).comp (contDiff_id.sub contDiff_const))

theorem nativeCylindricalEndPlateau_one {c : ℝ} (hc : 0 < c) (i : Fin 3)
    {y : ℝ} (hy : |y - nativeCylindricalEndHeight c i| ≤ c / 2) :
    nativeCylindricalEndPlateau c i y = 1 := by
  simp [nativeCylindricalEndPlateau, collarCutoff_zero hc hy]

theorem nativeCylindricalEndPlateau_zero {c : ℝ} (hc : 0 < c) (i : Fin 3)
    {y : ℝ} (hy : c ≤ |y - nativeCylindricalEndHeight c i|) :
    nativeCylindricalEndPlateau c i y = 0 := by
  simp [nativeCylindricalEndPlateau, collarCutoff_one hc hy]

/-- Near a selected full horizontal end line all other plateaux vanish. -/
theorem nativeCylindricalEndPlateau_other_zero {c : ℝ} (hc : 0 < c)
    (i j : Fin 3) (hij : i ≠ j) {y : ℝ}
    (hy : |y - nativeCylindricalEndHeight c i| ≤ c / 2) :
    nativeCylindricalEndPlateau c j y = 0 := by
  apply nativeCylindricalEndPlateau_zero hc j
  have hsep := nativeCylindricalEndHeight_separated hc i j hij
  have htri := abs_sub_le (nativeCylindricalEndHeight c i) y (nativeCylindricalEndHeight c j)
  rw [abs_sub_comm (nativeCylindricalEndHeight c i) y] at htri
  linarith

/-- An actual open neighborhood of the entire corresponding planar end line. -/
def nativeCylindricalEndNeighborhood (c : ℝ) (i : Fin 3) : Set ℂ :=
  {z | |z.im - nativeCylindricalEndHeight c i| < c / 2}

theorem isOpen_nativeCylindricalEndNeighborhood (c : ℝ) (i : Fin 3) :
    IsOpen (nativeCylindricalEndNeighborhood c i) :=
  isOpen_lt ((Complex.continuous_im.sub continuous_const).abs) continuous_const

theorem mem_nativeCylindricalEndNeighborhood_of_height {c : ℝ} (hc : 0 < c)
    (i : Fin 3) {z : ℂ} (hz : z.im = nativeCylindricalEndHeight c i) :
    z ∈ nativeCylindricalEndNeighborhood c i := by
  change |z.im - nativeCylindricalEndHeight c i| < c / 2
  rw [hz, sub_self, abs_zero]
  positivity

/-- Specialization uses the actual native trace rotation, not freely chosen
end heights. -/
theorem nativeCylindricalEndScale_pos {R : ℝ} (hR : 0 < R) :
    0 < R * horizontalTraceRotation.im := mul_pos hR horizontalTraceRotation_im_pos

end JainFirst.Pairwise
