module

public import Mathlib.LinearAlgebra.Basis.Defs
public import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
public import Mathlib.RingTheory.Ideal.Quotient.Defs

/-!
# A primitive unit detects scalar injectivity

For a free module over a commutative local ring, a vector nonzero modulo the
maximal ideal has a unit coordinate and admits a linear functional taking
value one. Scalar multiplication on this vector is therefore injective,
even when the coefficient ring has nilpotents and zero divisors.

This is the algebraic step of the finite-coefficient closed-open argument.
The actual Floer differential, cohomological unit and its nonzero residue
remain geometric inputs.
-/

@[expose] public section

namespace PrimitiveUnitInjectivity

variable {R M ι : Type*} [CommRing R] [AddCommGroup M] [Module R M]

theorem scalar_leftInverse (e : M) (ℓ : M →ₗ[R] R) (h : ℓ e = 1) :
    Function.LeftInverse ℓ (fun a : R => a • e) := by
  intro a
  rw [map_smul, h, smul_eq_mul, mul_one]

/-- No domain or reducedness assumption is required. -/
theorem scalar_injective (e : M) (ℓ : M →ₗ[R] R) (h : ℓ e = 1) :
    Function.Injective (fun a : R => a • e) :=
  (scalar_leftInverse e ℓ h).injective

theorem functional_of_unit_coord (b : Module.Basis ι R M) (e : M) (i : ι)
    (h : IsUnit (b.repr e i)) : ∃ ℓ : M →ₗ[R] R, ℓ e = 1 := by
  obtain ⟨a, ha⟩ := h
  refine ⟨(((a⁻¹ : Rˣ) : R)) • b.coord i, ?_⟩
  simp only [LinearMap.smul_apply, Module.Basis.coord_apply, smul_eq_mul, ← ha]
  simp

/-- The nonzero residue condition is stated in actual basis coordinates.
It is precisely nonvanishing of the vector in the corresponding residue
vector space, once the free-module base-change identification is installed. -/
theorem functional_of_nonzero_residue [IsLocalRing R]
    (b : Module.Basis ι R M) (e : M)
    (h : (fun i => Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (b.repr e i)) ≠ 0) :
    ∃ ℓ : M →ₗ[R] R, ℓ e = 1 := by
  have hi : ∃ i, IsUnit (b.repr e i) := by
    by_contra hn
    push Not at hn
    apply h
    funext i
    apply Ideal.Quotient.eq_zero_iff_mem.mpr
    exact (IsLocalRing.mem_maximalIdeal _).mpr (hn i)
  obtain ⟨i, hi⟩ := hi
  exact functional_of_unit_coord b e i hi

theorem scalar_injective_of_nonzero_residue [IsLocalRing R]
    (b : Module.Basis ι R M) (e : M)
    (h : (fun i => Ideal.Quotient.mk (IsLocalRing.maximalIdeal R) (b.repr e i)) ≠ 0) :
    Function.Injective (fun a : R => a • e) := by
  obtain ⟨ℓ, hℓ⟩ := functional_of_nonzero_residue b e h
  exact scalar_injective e ℓ hℓ
