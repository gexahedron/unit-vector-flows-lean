module

public import JainFirst.EquatorCompletion
public import JainFirst.EquatorJacobianCompletion
public import Mathlib.Algebra.MvPolynomial.PDeriv

/-!
# The characteristic-two critical-point caveat

The polynomial critical equations have zero Jacobian matrix in characteristic two. A
nondegenerate-critical-point theorem cannot be substituted for Smith's completed torus
theorem. The vanishing critical value, local Jacobian algebra, regularity of the ambient
completion and flat base change are already proved in the imported files.
-/

public noncomputable section

namespace JainFirst.Floer.V2

variable {k ι : Type} [Field k] [CharP k 2]

/-- Every entry in the Jacobian matrix of the quadratic critical equations vanishes.
This calculation needs no choice of roots and no nondegeneracy hypothesis. -/
theorem criticalEquation_jacobian_zero (q : ι → k) (i j : ι) :
    MvPolynomial.pderiv j (MvPolynomial.X i ^ 2 - MvPolynomial.C (q i)) =
      (0 : MvPolynomial ι k) := by
  rw [map_sub, MvPolynomial.pderiv_pow, MvPolynomial.pderiv_C]
  simp [CharTwo.two_eq_zero]

end JainFirst.Floer.V2
