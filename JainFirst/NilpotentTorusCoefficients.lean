module

public import Mathlib.Algebra.CharP.Two
public import Mathlib.Tactic.Ring

/-!
# Finite nilpotent torus coefficients

A square-zero perturbation of a unit in characteristic two is again a unit,
with the same square and with vanishing two-hemisphere sum. Applied to each
actual generator of `IteratedDualNumbers.Tower K n`, this supplies the finite
coefficient monodromies used to test closed-open injectivity.

This is finite algebra only. It does not identify the torus Floer complex,
prove a disc count, or construct the Smith transfer map.
-/

@[expose] public section

namespace NilpotentTorusCoefficients

variable {R : Type*} [CommRing R] [CharP R 2]

theorem perturbation_square (a u : R) (hu : u * u = 0) :
    (a + u) * (a + u) = a * a := by
  rw [CharTwo.add_mul_self, hu, add_zero]

/-- The inverse is written without any division on the coefficient ring. -/
theorem perturbation_mul_inverse (a : Rˣ) (u : R) (hu : u * u = 0) :
    ((a : R) + u) * (((a⁻¹ : Rˣ) : R) ^ 2 * ((a : R) + u)) = 1 := by
  calc
    _ = (((a⁻¹ : Rˣ) : R) ^ 2) * (((a : R) + u) * ((a : R) + u)) := by ring
    _ = (((a⁻¹ : Rˣ) : R) ^ 2) * ((a : R) * (a : R)) := by
      rw [perturbation_square _ _ hu]
    _ = ((((a⁻¹ : Rˣ) : R) * (a : R))) * ((((a⁻¹ : Rˣ) : R) * (a : R))) := by ring
    _ = 1 := by simp

/-- The monodromy `a + u` as an actual unit. -/
def monodromy (a : Rˣ) (u : R) (hu : u * u = 0) : Rˣ :=
  Units.mkOfMulEqOne ((a : R) + u)
    ((((a⁻¹ : Rˣ) : R) ^ 2) * ((a : R) + u))
    (perturbation_mul_inverse a u hu)

@[simp] theorem monodromy_val (a : Rˣ) (u : R) (hu : u * u = 0) :
    (monodromy a u hu : R) = (a : R) + u := rfl

/-- A form matching the familiar first-order inverse expansion. -/
theorem monodromy_inverse (a : Rˣ) (u : R) (hu : u * u = 0) :
    (((monodromy a u hu)⁻¹ : Rˣ) : R) =
      ((a⁻¹ : Rˣ) : R) + (((a⁻¹ : Rˣ) : R) ^ 2) * u := by
  change (((a⁻¹ : Rˣ) : R) ^ 2) * ((a : R) + u) = _
  calc
    _ = ((a⁻¹ : Rˣ) : R) * ((((a⁻¹ : Rˣ) : R) * (a : R))) +
        (((a⁻¹ : Rˣ) : R) ^ 2) * u := by ring
    _ = _ := by simp

/-- The two weighted hemisphere terms cancel in the finite coefficient ring. -/
theorem hemisphere_sum_zero (a : Rˣ) (u : R) (hu : u * u = 0) :
    (monodromy a u hu : R) + (a : R) ^ 2 *
      (((monodromy a u hu)⁻¹ : Rˣ) : R) = 0 := by
  let z := monodromy a u hu
  have hs : (z : R) * (z : R) = (a : R) ^ 2 := by
    exact (perturbation_square (a : R) u hu).trans (pow_two _).symm
  change (z : R) + (a : R) ^ 2 * (((z⁻¹ : Rˣ) : R)) = 0
  rw [← hs, mul_assoc]
  simpa using CharTwo.add_self_eq_zero (z : R)
