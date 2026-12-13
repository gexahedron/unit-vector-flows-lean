module
public import Mathlib.LinearAlgebra.Matrix.ToLin

/-! Write the same comparison and homotopy in the two coordinates of the triangular complex. -/

@[expose] public noncomputable section

namespace JainFirst.Unconditional.MovingTotalHomotopy

set_option autoImplicit false

variable {F A B T : Type} [Field F] [AddCommGroup A] [Module F A]
    [AddCommGroup B] [Module F B] [AddCommGroup T] [Module F T]

theorem change_coordinates (e : T ≃ₗ[F] A) (d : T →ₗ[F] T) (D : A →ₗ[F] A)
    (i : A →ₗ[F] B) (p : B →ₗ[F] A) (h : A →ₗ[F] A)
    (he : ∀ x, e (d x) = D (e x))
    (hH : ∀ x, x = p (i x) + (D (h x) + h (D x))) (x : T) :
    x = e.symm (p (i (e x))) +
      (d (e.symm (h (e x))) + e.symm (h (e (d x)))) := by
  apply e.injective
  simp only [map_add,he,e.apply_symm_apply]
  exact hH (e x)

end JainFirst.Unconditional.MovingTotalHomotopy
