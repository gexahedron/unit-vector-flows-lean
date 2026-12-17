module

public import JainFirst.TrineDiscBasis
public import JainFirst.TrineWeights
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# The weighted character of the trine pair

The diagonal coordinates give a character of the actual integral relative
homology. The two nonzero coordinates of a factor sphere ensure that its
weight is the product of the weights of the corresponding two disc classes.
-/

public noncomputable section

open CategoryTheory
open scoped BigOperators

namespace JainFirst

local notation "intCoeffs" => ModuleCat.of ℤ ℤ

variable {K : Type} [Field K]

/-- The relative character with the prescribed weights on the diagonal-oriented basis. -/
def trineRelativeCharacter (b : Fin 3 → Kˣ) :
    IntegralTrineRelativeSecondHomology →+ Additive Kˣ where
  toFun c := Additive.ofMul (∏ i, b i ^ (trineIntersection c i))
  map_zero' := by
    change Additive.ofMul (∏ i, b i ^ (trineIntersection 0 i)) = Additive.ofMul 1
    simp
  map_add' x y := by
    change Additive.ofMul (∏ i, b i ^ (trineIntersection (x + y) i)) =
      Additive.ofMul ((∏ i, b i ^ (trineIntersection x i)) *
        (∏ i, b i ^ (trineIntersection y i)))
    rw [map_add, ← Finset.prod_mul_distrib]
    congr 1
    apply Finset.prod_congr rfl
    intro i _
    rw [Pi.add_apply, zpow_add]

/-- Evaluating the character on the diagonal-oriented basis recovers the prescribed weight. -/
@[simp]
theorem trineRelativeCharacter_diagonalBasis (b : Fin 3 → Kˣ) (i : Fin 3) :
    trineRelativeCharacter b (trineDiagonalBasis i) = Additive.ofMul (b i) := by
  classical
  change Additive.ofMul (∏ j, b j ^ (trineIntersection (trineDiagonalBasis i) j)) = _
  rw [trineIntersection_trineDiagonalBasis, Finset.prod_eq_single i]
  · simp
  · intro j _ hj
    simp [Pi.single_eq_of_ne hj]
  · simp

/-- Evaluating the character on a factor sphere multiplies the other two weights. -/
theorem trineRelativeCharacter_sphere (b : Fin 3 → Kˣ) (p : TrineProduct) (i : Fin 3) :
    trineRelativeCharacter b
      ((trinePair.singularHomologyπ intCoeffs 2).hom (trineSphereFactorClass p i)) =
      Additive.ofMul (b (i + 1) * b (i + 2)) := by
  rw [trineSphereFactorClass_eq_add_diagonalBasis, map_add,
    trineRelativeCharacter_diagonalBasis, trineRelativeCharacter_diagonalBasis]
  rfl

/-- Weights with zero reciprocal sum give a relative character with zero sum on the
three diagonal-oriented basis classes and the prescribed values on factor spheres. -/
theorem exists_trineRelativeCharacter [IsAlgClosed K] (q : Fin 3 → Kˣ)
    (h : ∑ i, ((q i : K)⁻¹) = 0) :
    ∃ b : Fin 3 → Kˣ, (∑ i, (b i : K)) = 0 ∧
      ∀ (p : TrineProduct) (i : Fin 3),
        trineRelativeCharacter b
          ((trinePair.singularHomologyπ intCoeffs 2).hom (trineSphereFactorClass p i)) =
          Additive.ofMul (q i) := by
  obtain ⟨b₀, b₁, b₂, h₀, h₁, h₂, hsum⟩ := exists_trine_weights
    (Units.ne_zero (q 0)) (Units.ne_zero (q 1)) (Units.ne_zero (q 2))
    (by simpa only [Fin.sum_univ_three] using h)
  have hb₀ : b₀ ≠ 0 := by
    intro he
    exact Units.ne_zero (q 1) (h₁.symm.trans (by simp [he]))
  have hb₁ : b₁ ≠ 0 := by
    intro he
    exact Units.ne_zero (q 0) (h₀.symm.trans (by simp [he]))
  have hb₂ : b₂ ≠ 0 := by
    intro he
    exact Units.ne_zero (q 0) (h₀.symm.trans (by simp [he]))
  let b : Fin 3 → Kˣ := ![Units.mk0 b₀ hb₀, Units.mk0 b₁ hb₁, Units.mk0 b₂ hb₂]
  refine ⟨b, ?_, fun p i => ?_⟩
  · simpa [b, Fin.sum_univ_three] using hsum
  · rw [trineRelativeCharacter_sphere]
    congr 1
    apply Units.ext
    fin_cases i
    · exact h₀
    · exact h₁
    · exact h₂

end JainFirst
