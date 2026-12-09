module

public import Mathlib.RingTheory.AdicCompletion.Noetherian
public import Mathlib.Tactic.Abel

/-! # Adic survival of a projection class

If a closed idempotent is divisible modulo boundaries by a parameter in the
maximal ideal, its powers lie in every power of that ideal modulo boundaries.
Krull intersection in the finite module of matrices modulo boundaries then
makes the idempotent a boundary.
-/

@[expose] public section

namespace AdicIdempotent

variable {R A : Type*} [CommRing R] [Ring A] [Algebra R A]

/-- Krull intersection in the finite quotient by the boundary submodule. -/
theorem mem_of_scalar_power_congruences
    {M : Type*} [AddCommGroup M] [Module R M]
    [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R M]
    (B : Submodule R M) {x : R} {e : M}
    (hx : x ∈ IsLocalRing.maximalIdeal R)
    (h : ∀ n : ℕ, ∃ a : M, e - x ^ n • a ∈ B) : e ∈ B := by
  apply (Submodule.Quotient.mk_eq_zero B).mp
  apply IsHausdorff.haus' (I := IsLocalRing.maximalIdeal R)
  intro n
  rw [SModEq.zero]
  obtain ⟨a, ha⟩ := h n
  have he : (Submodule.Quotient.mk e : M ⧸ B) =
      x ^ n • (Submodule.Quotient.mk a : M ⧸ B) := by
    exact (Submodule.Quotient.eq B).mpr ha
  rw [he]
  exact Submodule.smul_mem_smul (Ideal.pow_mem_pow hx n) Submodule.mem_top

section Differential

variable (D : A →ₗ[R] A)
    (hprod : ∀ a b, D (a * b) = D a * b + a * D b)

include hprod

private theorem d_one : D 1 = 0 := by
  have h := hprod 1 1
  simp only [one_mul, mul_one] at h
  exact add_left_cancel (show D 1 + D 1 = D 1 + 0 by simpa using h.symm)

private theorem d_pow_zero {a : A} (ha : D a = 0) : ∀ n : ℕ, D (a ^ n) = 0
  | 0 => by simpa using d_one D hprod
  | n + 1 => by rw [pow_succ, hprod, d_pow_zero ha n, ha, zero_mul, mul_zero, add_zero]

private theorem range_mul_closed {x y : A} (hx : x ∈ LinearMap.range D)
    (hy : D y = 0) : x * y ∈ LinearMap.range D := by
  obtain ⟨z, rfl⟩ := hx
  exact ⟨z * y, by rw [hprod, hy, mul_zero, add_zero]⟩

private theorem closed_mul_range {x y : A} (hx : D x = 0)
    (hy : y ∈ LinearMap.range D) : x * y ∈ LinearMap.range D := by
  obtain ⟨z, rfl⟩ := hy
  exact ⟨x * z, by rw [hprod, hx, zero_mul, zero_add]⟩

private theorem mul_congruence {a a' b b' : A}
    (ha : a - a' ∈ LinearMap.range D) (hb : b - b' ∈ LinearMap.range D)
    (ca : D a' = 0) (cb : D b = 0) : a * b - a' * b' ∈ LinearMap.range D := by
  convert (LinearMap.range D).add_mem (range_mul_closed D hprod ha cb)
    (closed_mul_range D hprod ca hb) using 1
  simp only [sub_mul, mul_sub]
  abel

private theorem pow_congruence {a b : A}
    (h : a - b ∈ LinearMap.range D) (ca : D a = 0) (cb : D b = 0) :
    ∀ n : ℕ, a ^ n - b ^ n ∈ LinearMap.range D
  | 0 => by simp
  | n + 1 => by
    rw [pow_succ, pow_succ]
    exact mul_congruence D hprod (pow_congruence h ca cb n) h
      (d_pow_zero D hprod cb n) ca

private theorem projection_pow_congruence {e : A} (ce : D e = 0)
    (he : e * e - e ∈ LinearMap.range D) :
    ∀ n : ℕ, e ^ (n + 1) - e ∈ LinearMap.range D
  | 0 => by simp
  | n + 1 => by
    have h := mul_congruence D hprod (projection_pow_congruence ce he n)
      (show e - e ∈ LinearMap.range D by simp) ce ce
    convert (LinearMap.range D).add_mem h he using 1
    rw [pow_succ]
    abel

/-- Direct boundary version of the new survival lemma. It applies to the actual
matrix differential in characteristic two via its existing Leibniz law. No ring
structure on cohomology, and no scalar-square nullhomotopy, is required. -/
theorem projection_boundary_of_scalar_factor
    [IsNoetherianRing R] [IsLocalRing R] [Module.Finite R A]
    {x : R} {e a : A} (hx : x ∈ IsLocalRing.maximalIdeal R)
    (ce : D e = 0) (ca : D a = 0) (he : e * e - e ∈ LinearMap.range D)
    (hfactor : e - x • a ∈ LinearMap.range D) : e ∈ LinearMap.range D := by
  apply mem_of_scalar_power_congruences (LinearMap.range D) hx
  intro n
  cases n with
  | zero => exact ⟨e, by simp⟩
  | succ n =>
    refine ⟨a ^ (n + 1), ?_⟩
    have cxa : D (x • a) = 0 := by rw [map_smul, ca, smul_zero]
    have h₁ := (LinearMap.range D).neg_mem (projection_pow_congruence D hprod ce he n)
    have h₂ := pow_congruence D hprod hfactor ce cxa (n + 1)
    convert (LinearMap.range D).add_mem h₁ h₂ using 1
    rw [smul_pow]
    abel

end Differential

end AdicIdempotent
