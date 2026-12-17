module

public import JainFirst.Pairwise.TrineAngleChart
public import JainFirst.Pairwise.ExplicitTrineChart
public import Mathlib.Analysis.InnerProductSpace.Calculus

@[expose] public section

/-!
# Attach the one-arctangent chart to the native trine

The angular vectors below equal the existing radical chart, so they give
actual points of `JainFirst.trine`, not a separate abstract graph.
-/

namespace JainFirst.Pairwise.TrineAngles

noncomputable section
open scoped ContDiff

def angularTrine (r s : ℝ) : Fin 3 → Point3 :=
  ![firstPoint r s (Real.sqrt (1 - (r + s) ^ 2)),
    !₂[Real.sqrt (1 - r ^ 2) * Real.cos (2 * Real.pi / 3 + X r s),
       Real.sqrt (1 - r ^ 2) * Real.sin (2 * Real.pi / 3 + X r s), r],
    !₂[Real.sqrt (1 - s ^ 2) * Real.cos (-2 * Real.pi / 3 + Y r s),
       Real.sqrt (1 - s ^ 2) * Real.sin (-2 * Real.pi / 3 + Y r s), s]]

theorem angularTrine_eq_native {r s : ℝ} (h : 0 < discriminant r s) :
    angularTrine r s = trineChart r s := by
  obtain ⟨hx, hx'⟩ := X_horizontal h
  obtain ⟨hy, hy'⟩ := Y_horizontal h
  simp only [neg_mul] at hy hy'
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [angularTrine, trineChart, secondPoint, thirdPoint, hx, hx', hy, hy',
      A, B, C, discriminant, chartA, chartC, chartDiscriminant]

theorem angularTrine_is_unit_trine {r s : ℝ} (h : 0 < discriminant r s) :
    angularTrine r s 0 + angularTrine r s 1 + angularTrine r s 2 = 0 ∧
      ∀ i, ‖angularTrine r s i‖ = 1 := by
  rw [angularTrine_eq_native h]
  exact trineChart_is_unit_trine r s (sub_pos.mpr (domain_bounds h).2.2) h.le

/-- Actual membership in the repository's original sphere-product constraint. -/
theorem angularTrine_mem_trine {r s : ℝ} (h : 0 < discriminant r s) :
    ∃ u : JainFirst.trine, ∀ i, (u.val i : Vec3) = angularTrine r s i := by
  rw [angularTrine_eq_native h]
  exact trineChart_mem_trine r s (sub_pos.mpr (domain_bounds h).2.2) h.le

theorem contDiffAt_angularTrine {z : ℝ × ℝ} (hz : z ∈ domain) :
    ContDiffAt ℝ ∞ (fun w : ℝ × ℝ ↦ angularTrine w.1 w.2) z := by
  have hr : 1 - z.1 ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr (domain_bounds hz).1)
  have hs : 1 - z.2 ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr (domain_bounds hz).2.1)
  have hR : 1 - (z.1 + z.2) ^ 2 ≠ 0 := ne_of_gt (sub_pos.mpr (domain_bounds hz).2.2)
  have hra : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ ↦ Real.sqrt (1 - w.1 ^ 2)) z := by
    have h : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ ↦ 1 - w.1 ^ 2) z := by fun_prop
    exact h.sqrt hr
  have hsa : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ ↦ Real.sqrt (1 - w.2 ^ 2)) z := by
    have h : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ ↦ 1 - w.2 ^ 2) z := by fun_prop
    exact h.sqrt hs
  have hRa : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ ↦ Real.sqrt (1 - (w.1 + w.2) ^ 2)) z := by
    have h : ContDiffAt ℝ ∞ (fun w : ℝ × ℝ ↦ 1 - (w.1 + w.2) ^ 2) z := by fun_prop
    exact h.sqrt hR
  have hX := contDiffAt_X hz
  have hY := contDiffAt_Y hz
  apply contDiffAt_pi.mpr
  intro i
  apply contDiffAt_euclidean.mpr
  intro j
  fin_cases i <;> fin_cases j <;> dsimp [angularTrine, firstPoint] <;> fun_prop

end
end JainFirst.Pairwise.TrineAngles
