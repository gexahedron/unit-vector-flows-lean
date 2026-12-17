module

public import JainFirst.J0TriangleIntersections
public import TauCeti.Geometry.Manifold.Instances.OnePoint.VectorField
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic

/-!
# Diagonal holomorphic action fields along an arbitrary triangle disc

The three polynomial vector fields `1`, `z`, and `z²` are the complex infinitesimal
projective action. Their simultaneous evaluation on three Riemann spheres is invertible
exactly off the three pairwise diagonals. These are genuine holomorphic tangent sections,
including at infinity. Pullback along any holomorphic triangle disc therefore gives
holomorphic sections with one singular evaluation fibre in Maslov index two.
-/

public noncomputable section

open Complex Function Matrix Metric Polynomial Set TauCeti
open scoped BigOperators Manifold

namespace JainFirst

local notation "Iℂ" => 𝓘(ℂ, ℂ)

/-- The infinitesimal projective field whose affine coefficient is `z ^ j`. -/
def projectiveActionField (j : Fin 3) : OnePoint ℂ → ℂ :=
  OnePoint.polynomialVectorField (X ^ (j : ℕ))

/-- Each infinitesimal projective field is a holomorphic section of the sphere tangent
bundle. The value at infinity uses the inverted coordinate, rather than affine evaluation. -/
theorem holomorphic_projectiveActionField (j : Fin 3) :
    MDifferentiable Iℂ (Iℂ).tangent (fun x : OnePoint ℂ ↦
      (⟨x, projectiveActionField j x⟩ : TangentBundle Iℂ (OnePoint ℂ))) := by
  apply (OnePoint.mdifferentiable_tangent_iff _).2
  refine ⟨X ^ (j : ℕ), ?_, rfl⟩
  rw [Polynomial.mem_degreeLT]
  simp

private theorem projectiveActionField_infty (j : Fin 3) :
    projectiveActionField j OnePoint.infty = if j = 2 then -1 else 0 := by
  simp only [projectiveActionField, OnePoint.polynomialVectorField_infty,
    Polynomial.coeff_X_pow]
  fin_cases j <;> norm_num

private theorem projectiveActionField_coe (j : Fin 3) (z : ℂ) :
    projectiveActionField j (z : OnePoint ℂ) = z ^ (j : ℕ) := by
  simp [projectiveActionField]

/-- Simultaneous evaluation of the complex infinitesimal projective fields at three
labelled sphere points, in the preferred tangent coordinates at each point. -/
def projectiveActionMatrix (q : Fin 3 → OnePoint ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  fun i j ↦ projectiveActionField j (q i)

/-- At three finite points the action determinant is the Vandermonde product. -/
theorem det_projectiveActionMatrix_coe (x y z : ℂ) :
    (projectiveActionMatrix ![(x : OnePoint ℂ), y, z]).det =
      (y - x) * (z - x) * (z - y) := by
  simp [projectiveActionMatrix, projectiveActionField, Matrix.det_fin_three]
  ring

/-- Three pairwise distinct sphere points have independent infinitesimal projective
evaluations, and any coincidence makes that evaluation singular. -/
theorem det_projectiveActionMatrix_ne_zero_iff (q : Fin 3 → OnePoint ℂ) :
    (projectiveActionMatrix q).det ≠ 0 ↔
      q 0 ≠ q 1 ∧ q 0 ≠ q 2 ∧ q 1 ≠ q 2 := by
  have hq : q = ![q 0, q 1, q 2] := by ext i; fin_cases i <;> rfl
  rw [hq]
  generalize q 0 = x, q 1 = y, q 2 = z
  induction x using OnePoint.rec with
  | infty =>
    induction y using OnePoint.rec with
    | infty => simp [projectiveActionMatrix, Matrix.det_fin_three,
        projectiveActionField_infty]
    | coe y =>
      induction z using OnePoint.rec with
      | infty => simp [projectiveActionMatrix, Matrix.det_fin_three,
          projectiveActionField_infty]
      | coe z =>
        simp [projectiveActionMatrix, Matrix.det_fin_three, projectiveActionField_infty,
          projectiveActionField_coe, neg_add_eq_zero, ne_comm]
  | coe x =>
    induction y using OnePoint.rec with
    | infty =>
      induction z using OnePoint.rec with
      | infty => simp [projectiveActionMatrix, Matrix.det_fin_three,
          projectiveActionField_infty]
      | coe z =>
        simp [projectiveActionMatrix, Matrix.det_fin_three, projectiveActionField_infty,
          projectiveActionField_coe, add_neg_eq_zero, ne_comm]
    | coe y =>
      induction z using OnePoint.rec with
      | infty =>
        simp [projectiveActionMatrix, Matrix.det_fin_three, projectiveActionField_infty,
          projectiveActionField_coe, neg_add_eq_zero, ne_comm]
      | coe z =>
        rw [det_projectiveActionMatrix_coe]
        simp [sub_eq_zero, ne_comm, and_assoc]

namespace TrineHolomorphicDisc

/-- The three labelled sphere coordinates of an arbitrary triangle disc. -/
def sphereFactor (u : TrineHolomorphicDisc) (i : Fin 3) (z : ℂ) : OnePoint ℂ :=
  ![(u z).1, (u z).2.1, (u z).2.2] i

/-- Each sphere projection of a product-holomorphic disc is holomorphic. -/
theorem holomorphic_sphereFactor (u : TrineHolomorphicDisc) (i : Fin 3) :
    MDifferentiableOn Iℂ Iℂ (u.sphereFactor i) (ball 0 1) := by
  intro z hz
  have h := u.holomorphic z hz
  fin_cases i
  · exact h.fst
  · exact h.snd.fst
  · exact h.snd.snd

/-- The actual pullback action fields are holomorphic tangent sections along every
sphere projection of every triangle disc, without a single-target-chart assumption. -/
theorem holomorphic_pullbackActionField (u : TrineHolomorphicDisc) (i j : Fin 3) :
    MDifferentiableOn Iℂ (Iℂ).tangent (fun z ↦
      (⟨u.sphereFactor i z, projectiveActionField j (u.sphereFactor i z)⟩ :
        TangentBundle Iℂ (OnePoint ℂ))) (ball 0 1) :=
  (holomorphic_projectiveActionField j).comp_mdifferentiableOn (u.holomorphic_sphereFactor i)

/-- Evaluation of the diagonal projective action along an arbitrary triangle disc. -/
def actionMatrix (u : TrineHolomorphicDisc) (z : ℂ) : Matrix (Fin 3) (Fin 3) ℂ :=
  projectiveActionMatrix (fun i ↦ u.sphereFactor i z)

/-- In the interior, singular action evaluation is exactly intersection with one of
the three diagonals. This statement includes target points at infinity. -/
theorem det_actionMatrix_eq_zero_iff (u : TrineHolomorphicDisc) {z : ℂ}
    (hz : z ∈ ball (0 : ℂ) 1) :
    (u.actionMatrix z).det = 0 ↔ ∃ i, z ∈ u.diagonalPoints i := by
  have h := det_projectiveActionMatrix_ne_zero_iff (fun i ↦ u.sphereFactor i z)
  rw [actionMatrix]
  rw [← not_iff_not]
  have hz' := mem_ball_zero_iff.1 hz
  simpa [sphereFactor, diagonalPoints, diagonalFactors, hz', Fin.exists_fin_succ,
    ne_comm, and_assoc, and_left_comm, and_comm] using h

/-- The action fields are independent at every boundary point of an arbitrary disc. -/
theorem det_actionMatrix_boundary_ne_zero (u : TrineHolomorphicDisc) (w : Circle) :
    (u.actionMatrix w).det ≠ 0 := by
  apply (det_projectiveActionMatrix_ne_zero_iff _).2
  have h0 := u.diagonalFactors_ne_on_boundary 0 w.property
  have h1 := u.diagonalFactors_ne_on_boundary 1 w.property
  have h2 := u.diagonalFactors_ne_on_boundary 2 w.property
  exact ⟨h2, h1.symm, h0⟩

/-- A Maslov-two triangle disc has precisely one singular action-evaluation fibre.
Its collision is simple in the intrinsic diagonal chart. -/
theorem maslovTwo_unique_singular_actionMatrix (u : TrineHolomorphicDisc)
    (hμ : trineRelativeMaslov u.relClass = 2) :
    ∃ i a, u.relClass = trineDiagonalBasis i ∧ a ∈ ball (0 : ℂ) 1 ∧
      u.diagonalMultiplicity i a = 1 ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, (u.actionMatrix z).det = 0 ↔ z = a := by
  obtain ⟨i, a, hB, ha, hi, hm, hj⟩ := u.maslovTwo_unique_simple_collision hμ
  refine ⟨i, a, hB, ha, hm, fun z hz ↦ ?_⟩
  by_cases hzb : z ∈ ball (0 : ℂ) 1
  · rw [u.det_actionMatrix_eq_zero_iff hzb]
    constructor
    · rintro ⟨j, hzj⟩
      by_cases hji : j = i
      · simpa [hji, hi] using hzj
      · rw [hj j hji] at hzj
        exact False.elim hzj
    · intro hza
      exact ⟨i, hi.symm ▸ Set.mem_singleton_iff.2 hza⟩
  · have hzS : z ∈ sphere (0 : ℂ) 1 := by
      rw [mem_sphere_zero_iff_norm]
      exact le_antisymm (mem_closedBall_zero_iff.1 hz)
        (not_lt.1 (fun h ↦ hzb (mem_ball_zero_iff.2 h)))
    have hza : z ≠ a := fun h ↦ hzb (h ▸ ha)
    exact iff_of_false (u.det_actionMatrix_boundary_ne_zero ⟨z, hzS⟩) hza

end TrineHolomorphicDisc

end JainFirst
