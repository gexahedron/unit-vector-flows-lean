module

public import Mathlib.Algebra.Module.LinearMap.Defs

/-!
# Acyclicity descends through a regular scalar

The elementary algebra used in the manuscript's power-series proof of matrix
factorization non-orthogonality. This proves the descent step only; freeness,
regularity of each successive parameter, the power-series quotient models and
minimal matrix-factorization reduction remain separate hypotheses or bridges.

All gradings can be forgotten: `d` is the total square-zero differential on the
direct sum of the degree pieces, so this includes two-periodic complexes.
-/

@[expose] public section

namespace RegularParameterDescent

variable {R M N : Type*} [CommRing R]
  [AddCommGroup M] [Module R M] [AddCommGroup N] [Module R N]

/-- Elementwise acyclicity: every cycle is a boundary. -/
def Exact (d : M →ₗ[R] M) : Prop := ∀ z, d z = 0 → ∃ y, d y = z

/-- A cycle modulo a regular scalar is a boundary modulo that scalar.
The proof is the two-lift argument, without projective or global dimension. -/
theorem exact_mod_scalar (d : M →ₗ[R] M) (x : R)
    (hdd : ∀ z, d (d z) = 0) (hx : Function.Injective fun z : M => x • z)
    (he : Exact d) (z u : M) (hzu : d z = x • u) :
    ∃ y v : M, z = d y + x • v := by
  have hu : d u = 0 := by
    apply hx
    calc
      x • d u = d (x • u) := (map_smul d x u).symm
      _ = d (d z) := congrArg d hzu.symm
      _ = 0 := hdd z
      _ = x • (0 : M) := (smul_zero x).symm
  obtain ⟨v, hv⟩ := he u hu
  have hz : d (z - x • v) = 0 := by
    simp only [map_sub, map_smul, hv, hzu, sub_self]
  obtain ⟨y, hy⟩ := he (z - x • v) hz
  exact ⟨y, v, (eq_sub_iff_add_eq.mp hy).symm⟩

/-- The quotient-free exact sequence formulation. A surjective chain map
whose kernel is `xM` transports acyclicity when multiplication by `x` is
injective. Both differentials are actual linear maps. -/
theorem exact_of_regular_kernel (d : M →ₗ[R] M) (e : N →ₗ[R] N)
    (q : M →ₗ[R] N) (x : R)
    (hdd : ∀ z, d (d z) = 0) (hx : Function.Injective fun z : M => x • z)
    (hcompat : ∀ z, q (d z) = e (q z)) (hq : Function.Surjective q)
    (hker : ∀ z, q z = 0 ↔ ∃ v : M, z = x • v)
    (he : Exact d) : Exact e := by
  intro z hz
  obtain ⟨w, rfl⟩ := hq z
  have hd : q (d w) = 0 := by rw [hcompat, hz]
  obtain ⟨u, hu⟩ := (hker (d w)).mp hd
  obtain ⟨y, v, hy⟩ := exact_mod_scalar d x hdd hx he w u hu
  refine ⟨q y, ?_⟩
  have hv : q (x • v) = 0 := (hker (x • v)).mpr ⟨v, rfl⟩
  rw [← hcompat, hy, map_add, hv, add_zero]

/-- A nonzero module with zero differential is not acyclic. -/
theorem zero_not_exact [Nontrivial M] : ¬ Exact (0 : M →ₗ[R] M) := by
  intro h
  obtain ⟨z, hz⟩ := exists_ne (0 : M)
  obtain ⟨y, hy⟩ := h z rfl
  exact hz hy.symm
