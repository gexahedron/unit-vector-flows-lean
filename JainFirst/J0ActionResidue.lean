module

public import JainFirst.J0ActionFields
import all JainFirst.J0ActionFields
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.LinearAlgebra.FiniteDimensional.Basic

/-!
# The residue line of the diagonal projective action

Two distinct sphere points impose two independent conditions on an infinitesimal
projective transformation. Its isotropy therefore has complex dimension at most one.
The unique-collision theorem ensures that every fibre along a Maslov-two triangle disc
contains two distinct sphere points. Thus the residue bound holds on the actual disc,
including fibres that cross infinity.
-/

public noncomputable section

open Complex Function Matrix Metric Module Set TauCeti
open scoped BigOperators

namespace JainFirst

private theorem action_row_coe (q : Fin 3 → OnePoint ℂ) (c : Fin 3 → ℂ)
    {i : Fin 3} {x : ℂ} (hi : q i = (x : OnePoint ℂ)) :
    (projectiveActionMatrix q *ᵥ c) i = c 0 + x * c 1 + x ^ 2 * c 2 := by
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_three, projectiveActionMatrix, hi,
    projectiveActionField_coe]

private theorem action_row_infty (q : Fin 3 → OnePoint ℂ) (c : Fin 3 → ℂ)
    {i : Fin 3} (hi : q i = OnePoint.infty) :
    (projectiveActionMatrix q *ᵥ c) i = -c 2 := by
  simp [Matrix.mulVec, dotProduct, projectiveActionMatrix, hi,
    projectiveActionField_infty]

private theorem finrank_action_ker_le_of_infty_coe (q : Fin 3 → OnePoint ℂ)
    {i j : Fin 3} {x : ℂ} (hi : q i = OnePoint.infty) (hj : q j = (x : OnePoint ℂ)) :
    finrank ℂ (projectiveActionMatrix q).mulVecLin.ker ≤ 1 := by
  let K := (projectiveActionMatrix q).mulVecLin.ker
  let T : K →ₗ[ℂ] ℂ := (LinearMap.proj 1).comp K.subtype
  have hzero (c : K) (hc : T c = 0) : c = 0 := by
    have hc₁ : c.val 1 = 0 := hc
    have hc₂ : c.val 2 = 0 := by
      have h := congrFun c.property i
      change (projectiveActionMatrix q *ᵥ c.val) i = 0 at h
      rw [action_row_infty q c.val hi, neg_eq_zero] at h
      exact h
    have hc₀ : c.val 0 = 0 := by
      have h := congrFun c.property j
      change (projectiveActionMatrix q *ᵥ c.val) j = 0 at h
      simpa [action_row_coe q c.val hj, hc₁, hc₂] using h
    apply Subtype.ext
    ext k
    fin_cases k
    · exact hc₀
    · exact hc₁
    · exact hc₂
  have hinj : Injective T := by
    intro c d h
    exact sub_eq_zero.1 (hzero (c - d) (by rw [map_sub, h, sub_self]))
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

private theorem finrank_action_ker_le_of_coe_coe (q : Fin 3 → OnePoint ℂ)
    {i j : Fin 3} {x y : ℂ} (hi : q i = (x : OnePoint ℂ))
    (hj : q j = (y : OnePoint ℂ)) (hxy : x ≠ y) :
    finrank ℂ (projectiveActionMatrix q).mulVecLin.ker ≤ 1 := by
  let K := (projectiveActionMatrix q).mulVecLin.ker
  let T : K →ₗ[ℂ] ℂ := (LinearMap.proj 2).comp K.subtype
  have hzero (c : K) (hc : T c = 0) : c = 0 := by
    have hc₂ : c.val 2 = 0 := hc
    have hci : c.val 0 + x * c.val 1 + x ^ 2 * c.val 2 = 0 := by
      have h := congrFun c.property i
      exact (action_row_coe q c.val hi).symm.trans h
    have hcj : c.val 0 + y * c.val 1 + y ^ 2 * c.val 2 = 0 := by
      have h := congrFun c.property j
      exact (action_row_coe q c.val hj).symm.trans h
    rw [hc₂, mul_zero, add_zero] at hci hcj
    have hc₁ : c.val 1 = 0 := by
      have h : (x - y) * c.val 1 = 0 := by linear_combination hci - hcj
      exact (mul_eq_zero.1 h).resolve_left (sub_ne_zero.2 hxy)
    have hc₀ : c.val 0 = 0 := by simpa [hc₁] using hci
    apply Subtype.ext
    ext k
    fin_cases k
    · exact hc₀
    · exact hc₁
    · exact hc₂
  have hinj : Injective T := by
    intro c d h
    exact sub_eq_zero.1 (hzero (c - d) (by rw [map_sub, h, sub_self]))
  simpa using LinearMap.finrank_le_finrank_of_injective hinj

/-- Infinitesimal projective transformations fixing two distinct sphere points form
at most a complex line, even when one of the points is infinity. -/
theorem finrank_ker_projectiveActionMatrix_le_one (q : Fin 3 → OnePoint ℂ)
    {i j : Fin 3} (hij : q i ≠ q j) :
    finrank ℂ (projectiveActionMatrix q).mulVecLin.ker ≤ 1 := by
  generalize hi : q i = x at hij
  generalize hj : q j = y at hij
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => exact False.elim (hij rfl)
    | coe y => exact finrank_action_ker_le_of_infty_coe q hi hj
  | coe x =>
    induction y using OnePoint.rec with
    | infty => exact finrank_action_ker_le_of_infty_coe q hj hi
    | coe y =>
      exact finrank_action_ker_le_of_coe_coe q hi hj
        (fun h ↦ hij (congrArg (fun z : ℂ ↦ (z : OnePoint ℂ)) h))

/-- Along any Maslov-two triangle disc the complex isotropy of the projective action
has dimension at most one. In particular the singular fibre supports only one residue line. -/
theorem TrineHolomorphicDisc.maslovTwo_action_isotropy_le_one (u : TrineHolomorphicDisc)
    (hμ : trineRelativeMaslov u.relClass = 2) {z : ℂ} (hz : z ∈ closedBall (0 : ℂ) 1) :
    finrank ℂ (u.actionMatrix z).mulVecLin.ker ≤ 1 := by
  obtain ⟨i, a, _, ha, hi, _, hj⟩ := u.maslovTwo_unique_simple_collision hμ
  have hni : i + 1 ≠ i := by fin_cases i <;> decide
  have hne : (u.diagonalFactors (i + 1) z).1 ≠ (u.diagonalFactors (i + 1) z).2 := by
    intro he
    by_cases hzb : z ∈ ball (0 : ℂ) 1
    · have hm : z ∈ u.diagonalPoints (i + 1) := ⟨hzb, he⟩
      rw [hj _ hni] at hm
      exact hm
    · have hzS : z ∈ sphere (0 : ℂ) 1 := by
        rw [mem_sphere_zero_iff_norm]
        exact le_antisymm (mem_closedBall_zero_iff.1 hz)
          (not_lt.1 (fun h ↦ hzb (mem_ball_zero_iff.2 h)))
      exact u.diagonalFactors_ne_on_boundary _ hzS he
  fin_cases i
  · exact finrank_ker_projectiveActionMatrix_le_one _ (i := 2) (j := 0) hne
  · exact finrank_ker_projectiveActionMatrix_le_one _ (i := 0) (j := 1) hne
  · exact finrank_ker_projectiveActionMatrix_le_one _ (i := 1) (j := 2) hne

end JainFirst
