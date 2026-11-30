module

public import JainFirst.TrineDiscBasis
public import JainFirst.TrineMaslovValues
public import JainFirst.TrineRelativeBackground
public import JainFirst.BackgroundBrane
import all JainFirst.TrineRelativeBackground
import Mathlib.Tactic.FinCases

/-!
# The cyclic factor permutation on the trine relative classes

The cyclic factor permutation `σ (x, y, z) = (z, x, y)` of the three sphere factors
(`trinePairRotate`) satisfies `prⱼ ∘ σ = prⱼ₊₂` for the three cyclically ordered diagonal
projections. Since the intersection coordinates are defined through these projections,
the pushforward along `σ` shifts the intersection coordinates. Therefore `σ_* Bᵢ = Bᵢ₊₁`
exactly, with a plus sign. The Maslov homomorphism is `σ`-invariant, and `σ_*` carries the
factor sphere `Sᵢ` to `Sᵢ₊₁`. A relative background brane evaluates on the pushforward of
`Sᵢ` with the weight of factor `i + 1`, as expected from transport of the factor labels.
-/

@[expose] public noncomputable section

open CategoryTheory TauCeti

namespace JainFirst

local notation "intCoeffs" => ModuleCat.of ℤ ℤ

/-- Pushforward of the integral relative classes along the cyclic factor permutation. -/
def trineRotateClass :
    IntegralTrineRelativeSecondHomology →ₗ[ℤ] IntegralTrineRelativeSecondHomology :=
  (TopPair.singularHomologyMap trinePairRotate intCoeffs 2).hom

/-- Composing the cyclic permutation with a diagonal projection gives the previous one. -/
theorem trinePairRotate_comp_diagonalPairMap (j : Fin 3) :
    trinePairRotate ≫ trineDiagonalPairMap j = trineDiagonalPairMap (j + 2) := by
  apply TopPair.hom_ext_of_fst
  apply TopCat.ext
  intro p
  rw [TopPair.Hom.fst_comp, TopCat.comp_app, trineDiagonalPairMap_fst, trineDiagonalPairMap_fst]
  fin_cases j <;> rfl

/-- The pushforward shifts the three intersection coordinates. -/
theorem trineIntersection_trineRotateClass (B : IntegralTrineRelativeSecondHomology) (j : Fin 3) :
    trineIntersection (trineRotateClass B) j = trineIntersection B (j + 2) := by
  change (TopPair.singularHomologyMap (trineDiagonalPairMap j) intCoeffs 2 ≫
      diagonalRelativeDegree).hom (trineRotateClass B) =
    (TopPair.singularHomologyMap (trineDiagonalPairMap (j + 2)) intCoeffs 2 ≫
      diagonalRelativeDegree).hom B
  rw [← trinePairRotate_comp_diagonalPairMap, TopPair.singularHomologyMap_comp]
  rfl

/-- The cyclic factor permutation sends `Bᵢ` to `Bᵢ₊₁`, with a plus sign. -/
theorem trineRotateClass_diagonalBasis (i : Fin 3) :
    trineRotateClass (trineDiagonalBasis i) = trineDiagonalBasis (i + 1) := by
  apply trineIntersection_bijective.injective
  funext j
  rw [trineIntersection_trineRotateClass, trineIntersection_trineDiagonalBasis,
    trineIntersection_trineDiagonalBasis]
  fin_cases i <;> fin_cases j <;> decide

/-- The relative Maslov index is invariant under the cyclic factor permutation. -/
theorem trineRelativeMaslov_trineRotateClass (B : IntegralTrineRelativeSecondHomology) :
    trineRelativeMaslov.hom (trineRotateClass B) = trineRelativeMaslov.hom B := by
  have h : trineRelativeMaslov.hom ∘ₗ trineRotateClass = trineRelativeMaslov.hom := by
    apply trineDiagonalBasis.ext
    intro i
    change trineRelativeMaslov (trineRotateClass (trineDiagonalBasis i)) =
      trineRelativeMaslov (trineDiagonalBasis i)
    rw [trineRotateClass_diagonalBasis, trineRelativeMaslov_diagonalBasis,
      trineRelativeMaslov_diagonalBasis]
  exact LinearMap.congr_fun h B

/-- The cyclic permutation carries the relative factor sphere `Sᵢ` to `Sᵢ₊₁`. Base points
play no role in relative homology. -/
theorem trineRotateClass_sphereFactorClass (p p' : TrineProduct) (i : Fin 3) :
    trineRotateClass ((trinePair.singularHomologyπ intCoeffs 2).hom (trineSphereFactorClass p i)) =
      (trinePair.singularHomologyπ intCoeffs 2).hom (trineSphereFactorClass p' (i + 1)) := by
  rw [trineSphereFactorClass_eq_add_diagonalBasis, trineSphereFactorClass_eq_add_diagonalBasis,
    map_add, trineRotateClass_diagonalBasis, trineRotateClass_diagonalBasis]
  fin_cases i <;> rfl

/-- Pulling back a brane along the cyclic permutation shifts the diagonal weights. -/
theorem evaluate_pullback_trinePairRotate_diagonalBasis {M : ModuleCat.{0} ℤ}
    {χ : CohomologyTwo M trinePair.fst} (β : BackgroundBrane trinePair M χ) (i : Fin 3) :
    (β.pullback trinePairRotate).evaluate (trineDiagonalBasis i) =
      β.evaluate (trineDiagonalBasis (i + 1)) := by
  rw [BackgroundBrane.evaluate_pullback]
  exact congrArg β.evaluate (trineRotateClass_diagonalBasis i)

/-- Transport of the twisting weights: a brane of the background with factor weights `q`,
evaluated on the pushforward of the factor sphere `Sᵢ`, gives the weight `q (i + 1)` of the
image factor. -/
theorem evaluate_trineRotateClass_sphereFactorClass {K : Type} [Field K] [IsAlgClosed K]
    {q : Fin 3 → Kˣ}
    (β : BackgroundBrane trinePair (ModuleCat.of ℤ (Additive Kˣ)) (trineSphereBackground q))
    (p : TrineProduct) (i : Fin 3) :
    β.evaluate (trineRotateClass
      ((trinePair.singularHomologyπ intCoeffs 2).hom (trineSphereFactorClass p i))) =
      Additive.ofMul (q (i + 1)) := by
  rw [trineRotateClass_sphereFactorClass p p i]
  change β.evaluate
    (trinePair.singularHomologyπ intCoeffs 2 (trineSphereFactorClass p (i + 1))) = _
  exact (β.evaluate_absolute (trineSphereFactorClass p (i + 1))).trans
    (trineSphereBackground_kronecker_on_factor q p (i + 1))

end JainFirst
