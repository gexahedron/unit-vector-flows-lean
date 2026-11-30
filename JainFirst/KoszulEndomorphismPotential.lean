module

public import Mathlib.RingTheory.MvPowerSeries.Inverse
public import Mathlib.Algebra.CharP.Two
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# The local potential at the degenerate critical point in `N` variables

Over a field `K` let `R = K⟦t₁, …, t_N⟧` and `w = ∑ᵢ μᵢ tᵢ² / (1 + tᵢ)`. Each summand is
`tᵢ · wᵢ` with `wᵢ = μᵢ tᵢ / (1 + tᵢ) = tᵢ vᵢ` and `vᵢ = μᵢ (1 + tᵢ)⁻¹`, so `w` lies in
`(t₁, …, t_N)²` and `(tᵢ; wᵢ)` is Koszul data for `w`. In characteristic two each summand is
the equator summand `zᵢ + μᵢ² zᵢ⁻¹` at `zᵢ = μᵢ (1 + tᵢ)`.
-/

@[expose] public noncomputable section

open MvPowerSeries

namespace JainFirst.KoszulEndomorphism.Potential

universe u

variable {K : Type u} [Field K] {ι : Type*}

theorem one_add_X_mul_inv (i : ι) :
    (1 + X i : MvPowerSeries ι K) * (1 + X i)⁻¹ = 1 :=
  MvPowerSeries.mul_inv_cancel _ (by simp)

/-- The Koszul partner `wᵢ = μᵢ tᵢ (1 + tᵢ)⁻¹` of `tᵢ`. -/
def koszulPartner (μ : ι → K) (i : ι) : MvPowerSeries ι K := C (μ i) * X i * (1 + X i)⁻¹

/-- The local potential `w = ∑ᵢ tᵢ wᵢ`. -/
def potential [Fintype ι] (μ : ι → K) : MvPowerSeries ι K := ∑ i, X i * koszulPartner μ i

/-- `(1 + tᵢ) tᵢ wᵢ = μᵢ tᵢ²`. -/
theorem one_add_X_mul_summand (μ : ι → K) (i : ι) :
    (1 + X i) * (X i * koszulPartner μ i) = C (μ i) * X i ^ 2 := by
  have h := one_add_X_mul_inv (K := K) i
  simp only [koszulPartner]
  linear_combination (C (μ i) * X i ^ 2) * h

/-- Each Koszul partner is divisible by its coordinate, so `w ∈ (t₁, …, t_N)²`. -/
theorem potential_mem_sq [Fintype ι] (μ : ι → K) :
    potential μ ∈ Ideal.span (Set.range (X : ι → MvPowerSeries ι K)) ^ 2 := by
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  have hX : (X i : MvPowerSeries ι K) ∈ Ideal.span (Set.range X) :=
    Ideal.subset_span ⟨i, rfl⟩
  have : X i * koszulPartner μ i = (X i * X i) * (C (μ i) * (1 + X i)⁻¹) := by
    simp only [koszulPartner]; ring
  rw [this, pow_two]
  exact Ideal.mul_mem_right _ _ (Submodule.mul_mem_mul hX hX)

theorem two_eq_zero [CharP K 2] : (2 : MvPowerSeries ι K) = 0 := by
  have := congrArg (C (σ := ι) (R := K)) (CharTwo.two_eq_zero (R := K))
  rwa [map_ofNat, map_zero] at this

/-- In characteristic two, `tᵢ wᵢ = zᵢ + μᵢ² zᵢ⁻¹` with `zᵢ = μᵢ (1 + tᵢ)`. -/
theorem summand_eq [CharP K 2] {μ : ι → K} (i : ι) (hμ : μ i ≠ 0) :
    X i * koszulPartner μ i =
      C (μ i) * (1 + X i) + C (μ i ^ 2) * (C (μ i) * (1 + X i))⁻¹ := by
  have h := one_add_X_mul_inv (K := K) i
  have hC : C (μ i) * (C (μ i))⁻¹ = (1 : MvPowerSeries ι K) :=
    MvPowerSeries.mul_inv_cancel _ (by simpa using hμ)
  have h2 := two_eq_zero (K := K) (ι := ι)
  rw [MvPowerSeries.mul_inv_rev, map_pow]
  simp only [koszulPartner]
  linear_combination (-(C (μ i) * (1 - X i))) * h + (C (μ i) * (1 + X i)⁻¹) * hC +
    (-C (μ i) + C (μ i) * (1 + X i)⁻¹ - C (μ i) ^ 2 * (1 + X i)⁻¹ * (C (μ i))⁻¹) * h2

end JainFirst.KoszulEndomorphism.Potential
