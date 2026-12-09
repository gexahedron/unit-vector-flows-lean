module

public import JainFirst.ChosenSquareWeights
public import JainFirst.TrineRelativeBackground
public import JainFirst.TrineExactSequence
public import TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import TauCeti.AlgebraicTopology.Singular.Reduced
import all TauCeti.AlgebraicTopology.Cohomology.UniversalCoefficient
import all TauCeti.AlgebraicTopology.Cohomology.Kronecker
import all JainFirst.TrineRelativeBackground

/-! # Square weights and relative backgrounds over the chosen field (§§4.2 and 5) -/

public noncomputable section

open AlgebraicTopology CategoryTheory CategoryTheory.Limits TauCeti
open scoped BigOperators

namespace JainFirst

set_option backward.isDefEq.respectTransparency false

local instance squareTrineLinear : Linear ℤ (ModuleCat.{0} ℤ) := ModuleCat.instLinear

local notation "Zc" => ModuleCat.of ℤ ℤ
local notation "Uc" k => ModuleCat.of ℤ (Additive kˣ)

/-- In the exact sequence of a connected boundary, H₁(X)=0 gives H₁(X,L)=0. -/
theorem isZero_relativeH1 (P : TopPair.{0}) [PathConnectedSpace P.snd]
    (hx : IsZero ((TopCat.toSSet.obj P.fst).homology Zc 1)) : IsZero (P.singularHomology Zc 1) := by
  let δ := P.singularHomologyδ Zc 1 0
  let j := SSet.homologyMap (TopCat.toSSet.map P.map) Zc 0
  have : Mono j := mono_singularHomologyMap_zero_of_pathConnectedSpace Zc P.map
  have : Mono δ := (P.singularHomology_exact_relative Zc 1 0).mono_g (hx.eq_of_src _ _)
  apply IsZero.of_mono_eq_zero δ
  apply (cancel_mono j).mp
  exact (P.singularHomologyδ_comp Zc 1 0).trans zero_comp.symm

variable {k : Type} [Field k]

/-- Degree two evaluation is an equivalence for the trine pair with arbitrary
coefficients, including the unit group of a finite field. -/
@[expose] def trineRelativeEvaluation (M : ModuleCat ℤ) :
    trinePair.singularCohomology Zc ℤ M 2 ≃ (IntegralTrineRelativeSecondHomology ⟶ M) := by
  letI : PathConnectedSpace trinePair.snd := trineLevelPathConnectedSpace
  have : Projective (trinePair.singularHomology Zc 1) :=
    (isZero_relativeH1 trinePair isZero_homologyOne_trineProduct).projective
  exact (trinePair.singularKroneckerEquivSuccOfProjectiveHomology Zc M 1).toEquiv

/-- Explicit diagonal units in the cyclic order of the incident roots. -/
def chosenTrineUnits (r : Fin 3 → kˣ) (i : Fin 3) : kˣ :=
  r (i + 1) * r (i + 2) / r i

variable [CharP k 2]

/-- For the reciprocal roots of a circulation, the diagonal units equal the
two-root sums, cancel in characteristic two, and recover the sphere weights. -/
theorem chosenTrineUnits_spec (r : Fin 3 → kˣ) (hr : ∑ i, ((r i : k)⁻¹) = 0) :
    (∀ i, (chosenTrineUnits r i : k) = (r (i + 1) : k) + r (i + 2)) ∧
    (∑ i, (chosenTrineUnits r i : k)) = 0 ∧
    ∀ i, chosenTrineUnits r (i + 1) * chosenTrineUnits r (i + 2) = r i ^ 2 := by
  have rel := ChosenSquareWeights.inverse_triple_relation _ _ _
    (inv_ne_zero (r 0).ne_zero) (inv_ne_zero (r 1).ne_zero) (inv_ne_zero (r 2).ne_zero)
    (by simpa only [Fin.sum_univ_three] using hr)
  simp only [inv_inv] at rel
  have hcyc (i : Fin 3) : (r i : k) * r (i + 1) + r i * (r (i + 2) : k) +
      r (i + 1) * (r (i + 2) : k) = 0 := by
    fin_cases i
    · exact rel
    · change (r 1 : k) * r 2 + r 1 * (r 0 : k) + r 2 * (r 0 : k) = 0
      linear_combination rel
    · change (r 2 : k) * r 0 + r 2 * (r 1 : k) + r 0 * (r 1 : k) = 0
      linear_combination rel
  have hb (i : Fin 3) : (chosenTrineUnits r i : k) = (r (i + 1) : k) + r (i + 2) := by
    simpa [chosenTrineUnits] using (ChosenSquareWeights.weight_eq_quotient _ _ _ (r i).ne_zero (hcyc i)).symm
  refine ⟨hb, ?_, fun i => ?_⟩
  · rw [Fin.sum_univ_three, hb, hb, hb]
    change ((r 1 : k) + r 2) + (r 2 + (r 0 : k)) + (r 0 + (r 1 : k)) = 0
    linear_combination ChosenSquareWeights.sum_weights (r 0 : k) (r 1 : k) (r 2 : k)
  · apply Units.ext
    rw [Units.val_mul, hb, hb, Units.val_pow_eq_pow_val]
    have h11 : ∀ j : Fin 3, j + 1 + 1 = j + 2 := by decide
    have h12 : ∀ j : Fin 3, j + 1 + 2 = j := by decide
    have h21 : ∀ j : Fin 3, j + 2 + 1 = j := by decide
    have h22 : ∀ j : Fin 3, j + 2 + 2 = j + 1 := by decide
    rw [h11, h12, h21, h22, add_comm (r (i + 2) : k) (r i)]
    exact ChosenSquareWeights.product_weights _ _ _ (hcyc i)

/-- The prescribed finite diagonal units determine a relative cohomology class. -/
def squareTrineBackground (r : Fin 3 → kˣ) : trinePair.singularCohomology Zc ℤ (Uc k) 2 :=
  (trineRelativeEvaluation (Uc k)).symm (trineRelativeCharacterMorphism (chosenTrineUnits r))

omit [CharP k 2] in
theorem squareTrineBackground_evaluation (r : Fin 3 → kˣ) :
    trinePair.singularKronecker ℤ 2 (squareTrineBackground r) =
      trineRelativeCharacterMorphism (chosenTrineUnits r) := by
  simpa only [squareTrineBackground, trineRelativeEvaluation, LinearEquiv.coe_toEquiv,
    TopPair.singularKroneckerEquivSuccOfProjectiveHomology_apply] using
    (trineRelativeEvaluation (Uc k)).apply_symm_apply (trineRelativeCharacterMorphism (chosenTrineUnits r))

/-- The absolute image of this relative class takes the square weight on every
factor sphere, over the very same field. -/
theorem squareTrineBackground_sphere (r : Fin 3 → kˣ) (hr : ∑ i, ((r i : k)⁻¹) = 0)
    (p : TrineProduct) (i : Fin 3) :
    (trinePair.fst.singularKronecker ℤ 2
      (trinePair.singularCohomologyπ Zc ℤ (Uc k) 2 (squareTrineBackground r))).hom
        (trineSphereFactorClass p i) = Additive.ofMul (r i ^ 2) := by
  rw [TopPair.singularKronecker_singularCohomologyπ, squareTrineBackground_evaluation]
  exact (trineRelativeCharacter_sphere _ p i).trans (congrArg Additive.ofMul ((chosenTrineUnits_spec r hr).2.2 i))

/-- The UCT lift evaluates on the actual diagonal discs and restricts to the
ambient class with the stated sphere evaluations. -/
theorem exists_squareTrineLift (r : Fin 3 → kˣ) (hr : ∑ i, ((r i : k)⁻¹) = 0)
    (χ : trinePair.fst.singularCohomology Zc ℤ (Uc k) 2) (p : TrineProduct)
    (hχ : ∀ i, (trinePair.fst.singularKronecker ℤ 2 χ).hom
      (trineSphereFactorClass p i) = Additive.ofMul (r i ^ 2)) :
    ∃ β : trinePair.singularCohomology Zc ℤ (Uc k) 2,
      trinePair.singularCohomologyπ Zc ℤ (Uc k) 2 β = χ ∧
      ∀ i, (trinePair.singularKronecker ℤ 2 β).hom (trineDiagonalBasis i) =
        Additive.ofMul (chosenTrineUnits r i) := by
  refine ⟨squareTrineBackground r, ?_, fun i => ?_⟩
  · let : Projective (((singularHomologyFunctor _ 1).obj Zc).obj trinePair.fst) :=
      isZero_homologyOne_trineProduct.projective
    apply (trinePair.fst.singularKronecker_bijective_succ_of_projective_homology Zc (Uc k) 1).injective
    apply ModuleCat.hom_ext
    apply (trineSecondHomologyBasis p).ext
    intro i
    rw [trineSecondHomologyBasis_apply]
    exact (squareTrineBackground_sphere r hr p i).trans (hχ i).symm
  · rw [squareTrineBackground_evaluation]
    exact trineRelativeCharacter_diagonalBasis _ i

end JainFirst
