module

public import JainFirst.KoszulEndomorphismPotential
public import JainFirst.KoszulEndomorphismTensorOdd
public import Mathlib.RingTheory.MvPowerSeries.Inverse
import all JainFirst.MatrixFactorization
import all JainFirst.KoszulEndomorphismTensor
import all JainFirst.KoszulEndomorphismTensorKoszul
import all JainFirst.KoszulEndomorphismTensorOdd

/-!
# The `N`-variable Koszul factorization at the degenerate critical point

Over a field `K` let `R = K⟦t₀, …, tₙ⟧` and `w = ∑ᵢ μᵢ tᵢ² / (1 + tᵢ)`
(`JainFirst.KoszulEndomorphism.Potential.potential`). The Koszul data are
`(aᵢ, vᵢ) = (tᵢ, μᵢ (1 + tᵢ)⁻¹)`, so `aᵢ (aᵢ vᵢ) = tᵢ wᵢ`. The factorization
`K = K(t₀, v₀) ⊗ ⋯ ⊗ K(tₙ, vₙ)` of `w` has:

* `[id] ≠ 0` in `H⁰(End K)`, so `H⁰(End K) ≠ 0`;
* odd cocycles `eᵢ` with `[eᵢ] ≠ 0` in `H¹(End K)`;
* `eᵢ eᵢ = -vᵢ · id` and `eᵢ eⱼ + eⱼ eᵢ = 0` (`i ≠ j`) at cochain level, and
  `-vᵢ ≡ -μᵢ (mod tᵢ)`, which is `μᵢ` in characteristic two.

No hypothesis on the characteristic or on the `μᵢ` is needed for the nonvanishing.
-/

@[expose] public noncomputable section

open MvPowerSeries TauCeti

set_option backward.isDefEq.respectTransparency false

namespace JainFirst.KoszulEndomorphismTensor.Critical

universe u

variable {K : Type u} [Field K] {n : ℕ}

/-- The Koszul data `(tᵢ, μᵢ (1 + tᵢ)⁻¹)`. -/
def criticalData (μ : Fin (n + 1) → K) (i : Fin (n + 1)) :
    MvPowerSeries (Fin (n + 1)) K × MvPowerSeries (Fin (n + 1)) K :=
  (X i, C (μ i) * (1 + X i)⁻¹)

theorem finPotential_criticalData (μ : Fin (n + 1) → K) :
    finPotential n (criticalData μ) = KoszulEndomorphism.Potential.potential μ := by
  rw [finPotential_eq_sum, KoszulEndomorphism.Potential.potential]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  simp only [term, criticalData, KoszulEndomorphism.Potential.koszulPartner]
  ring

/-- The ideal `(t₀, …, tₙ)` of series with vanishing constant term. -/
abbrev augIdeal : Ideal (MvPowerSeries (Fin (n + 1)) K) := RingHom.ker constantCoeff

theorem augIdeal_le_jacobson : (augIdeal (K := K) (n := n)) ≤ Ideal.jacobson ⊥ := by
  intro x hx
  rw [Ideal.jacobson_bot, Ring.mem_jacobson_iff]
  intro y
  rw [MvPowerSeries.isUnit_iff_constantCoeff, map_add, map_mul, RingHom.mem_ker.mp hx]
  simp

theorem criticalData_mem (μ : Fin (n + 1) → K) (i : Fin (n + 1)) :
    (criticalData μ i).1 ∈ augIdeal := by
  simp [criticalData]

/-- The Koszul factorization of `w = ∑ᵢ μᵢ tᵢ² / (1 + tᵢ)` before transport along
`finPotential_criticalData`. -/
abbrev koszulData (μ : Fin (n + 1) → K) :
    TauCeti.MatrixFactorization (MvPowerSeries (Fin (n + 1)) K)
      (finPotential n (criticalData μ)) :=
  koszulTensor n (criticalData μ)

/-- **The `N`-variable Koszul factorization** of `w = ∑ᵢ μᵢ tᵢ² / (1 + tᵢ)`, the tensor
product of the rank-one factorizations `K(tᵢ, μᵢ (1 + tᵢ)⁻¹)`. -/
def criticalKoszulTensor (μ : Fin (n + 1) → K) :
    TauCeti.MatrixFactorization (MvPowerSeries (Fin (n + 1)) K)
      (KoszulEndomorphism.Potential.potential μ) :=
  finPotential_criticalData μ ▸ koszulData μ

theorem nontrivial_homology_cast {R : Type u} [CommRing R] {w w' : R} (h : w = w')
    (Y : TauCeti.MatrixFactorization R w) (i : ZMod 2) :
    Nontrivial ((JainFirst.MatrixFactorization.periodicHom (h ▸ Y) (h ▸ Y)).homology i) ↔
      Nontrivial ((JainFirst.MatrixFactorization.periodicHom Y Y).homology i) := by
  subst h
  rfl

/-- `[id] ≠ 0` in `H⁰(End K)`. -/
theorem unitClass_ne_zero (μ : Fin (n + 1) → K) : unitClass (koszulData μ) ≠ 0 :=
  unitClass_koszulTensor_ne_zero augIdeal_le_jacobson n _ (criticalData_mem μ)

/-- `[eᵢ] ≠ 0` in `H¹(End K)`. -/
theorem genClass_ne_zero (μ : Fin (n + 1) → K) (i : Fin (n + 1)) :
    genClass n (criticalData μ) i ≠ 0 :=
  KoszulEndomorphismTensor.genClass_ne_zero augIdeal_le_jacobson n _ (criticalData_mem μ) i

/-- **`H⁰(End K) ≠ 0`** for the Koszul factorization of `w = ∑ᵢ μᵢ tᵢ² / (1 + tᵢ)`. -/
theorem nontrivial_criticalEvenHomology (μ : Fin (n + 1) → K) :
    Nontrivial ((JainFirst.MatrixFactorization.periodicHom (criticalKoszulTensor μ)
      (criticalKoszulTensor μ)).homology 0) :=
  (nontrivial_homology_cast (finPotential_criticalData μ) (koszulData μ) 0).mpr
    (nontrivial_evenEndHomology_koszulTensor augIdeal_le_jacobson n _ (criticalData_mem μ))

/-- **`H¹(End K) ≠ 0`** for the Koszul factorization of `w = ∑ᵢ μᵢ tᵢ² / (1 + tᵢ)`. -/
theorem nontrivial_criticalOddHomology (μ : Fin (n + 1) → K) :
    Nontrivial ((JainFirst.MatrixFactorization.periodicHom (criticalKoszulTensor μ)
      (criticalKoszulTensor μ)).homology 1) :=
  (nontrivial_homology_cast (finPotential_criticalData μ) (koszulData μ) 1).mpr
    (nontrivial_oddEndHomology_koszulTensor augIdeal_le_jacobson n _ (criticalData_mem μ))

/-- The residue of the Clifford square: `eᵢ² = -vᵢ` and `-vᵢ ≡ -μᵢ (mod t)`. -/
theorem constantCoeff_gen_sq (μ : Fin (n + 1) → K) (i : Fin (n + 1)) :
    constantCoeff (-(criticalData μ i).2) = -μ i := by
  simp [criticalData, MvPowerSeries.constantCoeff_inv]

/-- In characteristic two the residue of `eᵢ²` is `μᵢ`: the Clifford algebra of the
quadratic form `∑ μᵢ xᵢ²`. -/
theorem constantCoeff_gen_sq_charTwo [CharP K 2] (μ : Fin (n + 1) → K) (i : Fin (n + 1)) :
    constantCoeff (-(criticalData μ i).2) = μ i := by
  rw [constantCoeff_gen_sq, CharTwo.neg_eq]

end JainFirst.KoszulEndomorphismTensor.Critical
