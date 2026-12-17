module

public import JainFirst.SphereIntersection
import Mathlib.Tactic

@[expose] public section

/-!
# Explicit local trine coordinates

This file checks the Euclidean geometry of the radical chart used in the
local Floer model. It constructs actual vectors in `EuclideanSpace ℝ (Fin 3)`,
proves conservation and unit length, and proves uniqueness of the positive
horizontal-imaginary branch. Smooth coordinate changes and the symplectic
shear are separate obligations, using ordinary sqrt/arctan calculus.
-/

namespace JainFirst.Pairwise

noncomputable section

abbrev Point3 := EuclideanSpace ℝ (Fin 3)

def chartA (r s : ℝ) : ℝ := -(1 / 2) + r * (r + s)
def chartC (r s : ℝ) : ℝ := -(1 / 2) + s * (r + s)
def chartDiscriminant (r s : ℝ) : ℝ := 3 / 4 - r ^ 2 - r * s - s ^ 2

def firstPoint (r s a : ℝ) : Point3 := !₂[a, 0, -r - s]
def secondPoint (r s a b : ℝ) : Point3 := !₂[chartA r s / a, b / a, r]
def thirdPoint (r s a b : ℝ) : Point3 := !₂[chartC r s / a, -b / a, s]

lemma chart_identities (r s a b : ℝ)
    (ha : a ^ 2 = 1 - (r + s) ^ 2) (hb : b ^ 2 = chartDiscriminant r s) :
    chartA r s + chartC r s = -a ^ 2 ∧
    (chartA r s) ^ 2 + b ^ 2 = (1 - r ^ 2) * a ^ 2 ∧
    (chartC r s) ^ 2 + b ^ 2 = (1 - s ^ 2) * a ^ 2 := by
  rw [ha, hb]
  dsimp [chartA, chartC, chartDiscriminant]
  constructor
  · ring
  constructor <;> ring

lemma chart_geometry (r s a b : ℝ) (ha0 : a ≠ 0)
    (ha : a ^ 2 = 1 - (r + s) ^ 2) (hb : b ^ 2 = chartDiscriminant r s) :
    firstPoint r s a + secondPoint r s a b + thirdPoint r s a b = 0 ∧
    ‖firstPoint r s a‖ = 1 ∧ ‖secondPoint r s a b‖ = 1 ∧
    ‖thirdPoint r s a b‖ = 1 := by
  obtain ⟨hac, hab, hcb⟩ := chart_identities r s a b ha hb
  have hnorm1 : ‖firstPoint r s a‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [firstPoint, Fin.sum_univ_succ]
    nlinarith [ha]
  have hnorm2 : ‖secondPoint r s a b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_succ, secondPoint]
    field_simp [ha0]
    nlinarith [hab]
  have hnorm3 : ‖thirdPoint r s a b‖ ^ 2 = 1 := by
    rw [EuclideanSpace.real_norm_sq_eq]
    simp [Fin.sum_univ_succ, thirdPoint]
    field_simp [ha0]
    nlinarith [hcb]
  refine ⟨?_, ?_, ?_, ?_⟩
  · ext i
    fin_cases i
    · simp [firstPoint, secondPoint, thirdPoint]
      field_simp [ha0]
      nlinarith [hac]
    · simp [firstPoint, secondPoint, thirdPoint]
      ring
    · simp [firstPoint, secondPoint, thirdPoint]
      ring
  · nlinarith [norm_nonneg (firstPoint r s a)]
  · nlinarith [norm_nonneg (secondPoint r s a b)]
  · nlinarith [norm_nonneg (thirdPoint r s a b)]

def trineChart (r s : ℝ) : Fin 3 → Point3 :=
  let a := Real.sqrt (1 - (r + s) ^ 2)
  let b := Real.sqrt (chartDiscriminant r s)
  ![firstPoint r s a, secondPoint r s a b, thirdPoint r s a b]

/-- The explicit formula is a unit trine on its stated open parameter domain. -/
theorem trineChart_is_unit_trine (r s : ℝ)
    (ha : 0 < 1 - (r + s) ^ 2) (hb : 0 ≤ chartDiscriminant r s) :
    trineChart r s 0 + trineChart r s 1 + trineChart r s 2 = 0 ∧
    ∀ i, ‖trineChart r s i‖ = 1 := by
  have h := chart_geometry r s
    (Real.sqrt (1 - (r + s) ^ 2)) (Real.sqrt (chartDiscriminant r s))
    (ne_of_gt (Real.sqrt_pos.mpr ha)) (Real.sq_sqrt ha.le) (Real.sq_sqrt hb)
  refine ⟨h.1, ?_⟩
  intro i
  fin_cases i
  · exact h.2.1
  · exact h.2.2.1
  · exact h.2.2.2

/-- The displayed vectors give a point of the graph project's trine constraint. -/
theorem trineChart_mem_trine (r s : ℝ)
    (ha : 0 < 1 - (r + s) ^ 2) (hb : 0 ≤ chartDiscriminant r s) :
    ∃ u : trine, ∀ i, (u.val i : Vec3) = trineChart r s i := by
  obtain ⟨hsum, hu⟩ := trineChart_is_unit_trine r s ha hb
  let u : Fin 3 → UnitSphere := fun i ↦ ⟨trineChart r s i, mem_sphere_zero_iff_norm.mpr (hu i)⟩
  have hm : u ∈ trine := by
    change (∑ i, trineChart r s i) = 0
    simpa only [Fin.sum_univ_three] using hsum
  exact ⟨⟨u, hm⟩, fun _ ↦ rfl⟩

/-- The positive-imaginary branch is forced by the unit and trine equations. -/
theorem chart_positive_branch_unique (r s a b x y : ℝ)
    (ha0 : 0 < a) (hb0 : 0 < b) (hy0 : 0 < y)
    (ha : a ^ 2 = 1 - (r + s) ^ 2) (hb : b ^ 2 = chartDiscriminant r s)
    (hdot : a * x - (r + s) * r = -(1 / 2))
    (hnorm : x ^ 2 + y ^ 2 + r ^ 2 = 1) :
    x = chartA r s / a ∧ y = b / a := by
  have hx : a * x = chartA r s := by
    dsimp [chartA]
    nlinarith [hdot]
  have hprod : (a * x) ^ 2 + (a * y) ^ 2 = (1 - r ^ 2) * a ^ 2 := by
    nlinarith [congrArg (fun z : ℝ => z * a ^ 2) hnorm]
  have hrad := (chart_identities r s a b ha hb).2.1
  rw [hx] at hprod
  have hay : a * y = b := by
    nlinarith [mul_pos ha0 hy0]
  constructor
  · apply (eq_div_iff (ne_of_gt ha0)).mpr
    nlinarith [hx]
  · apply (eq_div_iff (ne_of_gt ha0)).mpr
    nlinarith [hay]

end
end JainFirst.Pairwise
