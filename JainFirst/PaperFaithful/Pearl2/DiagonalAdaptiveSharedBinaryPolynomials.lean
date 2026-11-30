module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryRoots
public import Mathlib.Algebra.Polynomial.Div
public import Mathlib.Algebra.Polynomial.RingDivision
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryRoots

/-! The ordered input transformations are translations of actual cubic polynomials. -/

public noncomputable section

open Function Polynomial

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2250000

/-- The projective coordinates are the four coefficients in ascending order. -/
def sharedBinaryPolynomial (v : Fin 4 → ℝ) : ℝ[X] :=
  C (v 0) + C (v 1) * X + C (v 2) * X ^ 2 + C (v 3) * X ^ 3

theorem sharedBinaryPolynomial_coeff (v : Fin 4 → ℝ) (j : Fin 4) :
    (sharedBinaryPolynomial v).coeff j.val = v j := by
  fin_cases j <;>
    norm_num [sharedBinaryPolynomial, coeff_add, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow]

theorem sharedBinaryPolynomial_coeff_of_ge (v : Fin 4 → ℝ) {n : ℕ} (hn : 4 ≤ n) :
    (sharedBinaryPolynomial v).coeff n = 0 := by
  have h0 : n ≠ 0 := by omega
  have h1 : n ≠ 1 := by omega
  have h2 : n ≠ 2 := by omega
  have h3 : n ≠ 3 := by omega
  simp [sharedBinaryPolynomial, coeff_C_mul, coeff_C, coeff_X, coeff_X_pow, h0, h2, h3, Ne.symm h1]

theorem sharedBinaryPolynomial_injective : Injective sharedBinaryPolynomial := by
  intro v w h
  funext j
  have he := congrArg (fun P : ℝ[X] ↦ P.coeff j.val) h
  simpa only [sharedBinaryPolynomial_coeff] using he

theorem sharedBinaryPolynomial_ne_zero {v : Fin 4 → ℝ} (hv : v ≠ 0) :
    sharedBinaryPolynomial v ≠ 0 := by
  intro h
  apply hv
  apply sharedBinaryPolynomial_injective
  simpa [sharedBinaryPolynomial] using h

theorem sharedBinaryPolynomial_of_coeffs (P : ℝ[X]) (hP : P.natDegree ≤ 3) :
    sharedBinaryPolynomial (fun j ↦ P.coeff j.val) = P := by
  ext n
  by_cases hn : n < 4
  · exact sharedBinaryPolynomial_coeff _ ⟨n, hn⟩
  · rw [sharedBinaryPolynomial_coeff_of_ge _ (by omega), coeff_eq_zero_of_natDegree_lt (by omega : P.natDegree < n)]

/-- The explicit projective matrix gives literal translation of the variable. -/
theorem sharedBinaryPolynomial_translate (a : ℝ) (v : Fin 4 → ℝ) :
    sharedBinaryPolynomial (sharedBinaryShearLinear a v) =
      (sharedBinaryPolynomial v).comp (X + C a) := by
  change C (v 0 + a * v 1 + a ^ 2 * v 2 + a ^ 3 * v 3) +
      C (v 1 + 2 * a * v 2 + 3 * a ^ 2 * v 3) * X +
      C (v 2 + 3 * a * v 3) * X ^ 2 + C (v 3) * X ^ 3 = _
  simp [sharedBinaryPolynomial, add_comp, mul_comp, pow_comp, C_ofNat]
  ring

theorem sharedBinaryPolynomial_smul (a : ℝ) (v : Fin 4 → ℝ) :
    sharedBinaryPolynomial (a • v) = C a * sharedBinaryPolynomial v := by
  simp [sharedBinaryPolynomial, Pi.smul_apply]
  ring

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
