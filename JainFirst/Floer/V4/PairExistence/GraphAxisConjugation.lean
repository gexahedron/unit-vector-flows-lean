module

public import JainFirst.Floer.V4.PairExistence.GraphAxisRotation
import all JainFirst.TiltedTorusRotations

/-!
# Covariance of the actual round rotation exponential

Simultaneously changing the sphere point and axis by an orthogonal
rotation conjugates their exponential action. This is the exact
conjugation used by the upper Hamiltonian boundary.
-/

public noncomputable section

open Function Manifold Matrix NormedSpace Set TauCeti WithLp
open scoped ContDiff Manifold Matrix.Norms.Operator

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local notation "R³" => (Fin 3 → ℝ)
local notation "M₃" => Matrix (Fin 3) (Fin 3) ℝ
local notation "SO₃" => Matrix.specialOrthogonalGroup (Fin 3) ℝ

private theorem graphRotation_semiconj_crossMatrix (R : SO₃) (a : R³) :
    SemiconjBy (R : M₃) (crossProductMatrix ℝ a) (crossProductMatrix ℝ ((R : M₃) *ᵥ a)) := by
  apply Matrix.ext_of_mulVec_single
  intro i
  rw [← mulVec_mulVec, ← mulVec_mulVec, crossProductMatrix_mulVec, crossProductMatrix_mulVec]
  exact (Matrix.mulVec_cross_mulVec_of_mem_specialOrthogonalGroup R.property _ _).symm

/-- Multiplication by a round rotation commutes with exponentiating the
correspondingly rotated axis. -/
theorem graphRotation_semiconj_axisExp (R : SO₃) (a : R³) (t : ℝ) :
    SemiconjBy (R : M₃) (exp (t • crossProductMatrix ℝ a))
      (exp (t • crossProductMatrix ℝ ((R : M₃) *ᵥ a))) := by
  have h : SemiconjBy (R : M₃) (t • crossProductMatrix ℝ a)
      (t • crossProductMatrix ℝ ((R : M₃) *ᵥ a)) := by
    change (R : M₃) * (t • crossProductMatrix ℝ a) =
      (t • crossProductMatrix ℝ ((R : M₃) *ᵥ a)) * (R : M₃)
    rw [mul_smul_comm, smul_mul_assoc]
    exact congrArg (t • ·) (graphRotation_semiconj_crossMatrix R a).eq
  exact h.exp_right

variable {D : Type} [Fintype D]

/-- The literal product of sphere rotations conjugates the literal axis
exponential, independently in every dart. -/
theorem graphAxisRotation_equivariant (R : D → SO₃) (a : D → R³)
    (t : ℝ) (x : D → UnitSphere) :
    TiltedTorus.productRotation R (graphAxisRotation a t x) =
      graphAxisRotation (fun d ↦ (R d : M₃) *ᵥ a d) t (TiltedTorus.productRotation R x) := by
  funext d
  apply Subtype.ext
  apply ofLp_injective (p := 2)
  change ofLp (TiltedTorus.sphereRotation (R d) (graphAxisRotation a t x d) : Vec3) = _
  rw [TiltedTorus.sphereRotation_coordinates, graphAxisRotation_coordinates,
    graphAxisRotation_coordinates, mulVec_mulVec]
  change ((R d : M₃) * exp (t • crossProductMatrix ℝ (a d))) *ᵥ ofLp (x d : Vec3) =
    exp (t • crossProductMatrix ℝ ((R d : M₃) *ᵥ a d)) *ᵥ
      ofLp (TiltedTorus.sphereRotation (R d) (x d) : Vec3)
  rw [TiltedTorus.sphereRotation_coordinates, mulVec_mulVec,
    (graphRotation_semiconj_axisExp (R d) (a d) t).eq]

/-- Transport of a raw vector to the target and back by the inverse
rotation is exact. -/
theorem graphRotation_mulVec_inv_mulVec (R : SO₃) (v : R³) :
    (R : M₃) *ᵥ ((R⁻¹ : SO₃) : M₃) *ᵥ v = v := by
  rw [mulVec_mulVec]
  have h := congrArg Subtype.val (mul_inv_cancel R)
  change (R : M₃) * ((R⁻¹ : SO₃) : M₃) = 1 at h
  rw [h, one_mulVec]

theorem graphAxisRotation_zero_axis (t : ℝ) (x : D → UnitSphere) :
    graphAxisRotation (fun _ ↦ 0) t x = x := by
  funext d
  apply Subtype.ext
  apply ofLp_injective (p := 2)
  rw [graphAxisRotation_coordinates, map_zero, smul_zero, exp_zero, one_mulVec]

/-- Scaling an axis before applying the rotation equals scaling its time. -/
theorem graphAxisRotation_smul_axis (a : D → R³) (s t : ℝ) (x : D → UnitSphere) :
    graphAxisRotation (s • a) t x = graphAxisRotation a (t * s) x := by
  funext d
  apply Subtype.ext
  apply ofLp_injective (p := 2)
  simp only [graphAxisRotation_coordinates, Pi.smul_apply, map_smul, smul_smul]

end JainFirst.Floer.V4
