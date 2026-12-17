module

public import JainFirst.J0TriangleMarkedIsolation
public import JainFirst.Pairwise.NativeTrineIntersectionDegrees
public import JainFirst.SquareTrineBackground
import all JainFirst.Floer.TriangleDiscCounts
import all JainFirst.SquareTrineBackground

/-!
# The actual round triangle potential over the chosen coefficients

The sum below is over the full native one-marked Maslov-two evaluation fibre.
Its finiteness and the equality of its three classwise counts are already
proved for the round product structure. Consequently cancellation works over
any commutative ring of characteristic two. For a field, the canonical
doubled projection character has exactly the required three weights.

No algebraic closure, comparison of almost complex structures, generic
marked-point choice, or assumed finiteness of a moduli space occurs here.
Native Fredholm charts and gluing are separate analytic assertions.
-/

@[expose] public noncomputable section

open Function TauCeti
open scoped BigOperators

namespace JainFirst.Pairwise

open Floer NativeTrineWeights

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

/-- The finite weighted sum over the actual round, one-marked, Maslov-two
triangle discs through the specified point. -/
def roundTriangleWeightedCount {R : Type*} [CommRing R]
    (weight : IntegralTrineRelativeSecondHomology → R) (p : triangle) : R :=
  letI := Fintype.ofFinite (MaslovTwoEvaluationFiber (L := triangle)
    triangleProductStructure (fun B ↦ trineRelativeMaslov B) p)
  ∑ u : MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
      (fun B ↦ trineRelativeMaslov B) p, weight u.1.val

/-- The actual geometric count has a common coefficient on its three
supported classes, for every characteristic-two coefficient ring. -/
theorem roundTriangleWeightedCount_eq_common_mul_sum
    {R : Type*} [CommRing R] [CharP R 2]
    (weight : IntegralTrineRelativeSecondHomology → R) (p : triangle) :
    roundTriangleWeightedCount weight p =
      ZMod.castHom (dvd_refl 2) R (triangleEvaluationCount triangleProductStructure p 0) *
        ∑ i : Fin 3, weight (trineDiagonalBasis i) := by
  classical
  let e := triangleEvaluationPartition (J := triangleProductStructure) (p := p)
    triangle_product_maslovTwo_support
  let (i : Fin 3) : Fintype (DiscEvaluationFiber (L := triangle)
      triangleProductStructure (trineDiagonalBasis i) p) := Fintype.ofFinite _
  let : Fintype (MaslovTwoEvaluationFiber (L := triangle) triangleProductStructure
      (fun B ↦ trineRelativeMaslov B) p) := Fintype.ofFinite _
  unfold roundTriangleWeightedCount
  calc
    _ = ∑ u : Σ i : Fin 3, DiscEvaluationFiber (L := triangle)
          triangleProductStructure (trineDiagonalBasis i) p,
        weight (trineDiagonalBasis u.1) := by
      symm
      exact Fintype.sum_equiv e _ _ fun _ ↦ rfl
    _ = ∑ i : Fin 3, ZMod.castHom (dvd_refl 2) R
          (triangleEvaluationCount triangleProductStructure p i) *
        weight (trineDiagonalBasis i) := by
      rw [Fintype.sum_sigma]
      apply Finset.sum_congr rfl
      intro i _
      simp [triangleEvaluationCount, discEvaluationCount,
        Nat.card_eq_fintype_card, nsmul_eq_mul]
    _ = ∑ i : Fin 3, ZMod.castHom (dvd_refl 2) R
          (triangleEvaluationCount triangleProductStructure p 0) *
        weight (trineDiagonalBasis i) := by
      apply Finset.sum_congr rfl
      intro i _
      rw [j0R5_triangleEvaluationDegreesEqual_product p i]
    _ = _ := (Finset.mul_sum _ _ _).symm

/-- Cancellation on the actual finite fibre needs only the sum of its three
class weights, including for ring coefficients. -/
theorem roundTriangleWeightedCount_eq_zero
    {R : Type*} [CommRing R] [CharP R 2]
    (weight : IntegralTrineRelativeSecondHomology → R)
    (hweight : ∑ i : Fin 3, weight (trineDiagonalBasis i) = 0) (p : triangle) :
    roundTriangleWeightedCount weight p = 0 := by
  rw [roundTriangleWeightedCount_eq_common_mul_sum, hweight, mul_zero]

/-- The doubled native degrees of a minimal diagonal class are -1 in that
coordinate and +1 in each of the other two coordinates. -/
theorem nativeTrineDoubleDegrees_diagonalBasis (i j : Fin 3) :
    nativeTrineDoubleDegrees (trineDiagonalBasis i) j =
      if j = i then -1 else 1 := by
  rw [nativeTrineDoubleDegrees_eq_intersections, trineIntersection_trineDiagonalBasis]
  fin_cases i <;> fin_cases j <;> norm_num [Pi.single_apply]

/-- The literal doubled-degree monomial also makes sense over a coefficient
ring, where all three specified coefficients are units. -/
def doubledTrineUnitWeight {R : Type*} [CommRing R]
    (lambda : Fin 3 → Rˣ) (B : IntegralTrineRelativeSecondHomology) : Rˣ :=
  ∏ i : Fin 3, lambda i ^ nativeTrineDoubleDegrees B i

theorem doubledTrineUnitWeight_diagonalBasis {R : Type*} [CommRing R]
    (lambda : Fin 3 → Rˣ) (i : Fin 3) :
    doubledTrineUnitWeight lambda (trineDiagonalBasis i) =
      lambda (i + 1) * lambda (i + 2) / lambda i := by
  unfold doubledTrineUnitWeight
  simp_rw [nativeTrineDoubleDegrees_diagonalBasis]
  fin_cases i <;>
    norm_num [Fin.prod_univ_three, div_eq_mul_inv] <;> ac_rfl

/-- Reciprocal circulation weights have a single common unit denominator. -/
theorem doubledTrineUnitWeight_inverse_diagonalBasis {R : Type*} [CommRing R]
    (f : Fin 3 → Rˣ) (i : Fin 3) :
    doubledTrineUnitWeight (fun j ↦ (f j)⁻¹) (trineDiagonalBasis i) =
      (f i) ^ 2 * (∏ j : Fin 3, f j)⁻¹ := by
  rw [doubledTrineUnitWeight_diagonalBasis]
  fin_cases i <;>
    simp [Fin.prod_univ_three, div_eq_mul_inv, pow_two,
      mul_comm, mul_left_comm, mul_assoc]
  rw [mul_left_comm (f 1) ((f 0)⁻¹)]
  simp

/-- The actual round potential vanishes already over the universal kind of
coefficient ring: no passage to its fraction field or new geometric count is
needed. The only weight hypothesis is the literal circulation relation. -/
theorem roundTriangleWeightedCount_inverse_eq_zero
    {R : Type*} [CommRing R] [CharP R 2]
    (f : Fin 3 → Rˣ) (hflow : ∑ i : Fin 3, (f i : R) = 0) (p : triangle) :
    roundTriangleWeightedCount
      (fun B ↦ (doubledTrineUnitWeight (fun i ↦ (f i)⁻¹) B : R)) p = 0 := by
  apply roundTriangleWeightedCount_eq_zero
  have htwo : (2 : R) = 0 := CharP.cast_eq_zero R 2
  have hs : ∑ i : Fin 3, (f i : R) ^ 2 = 0 := by
    have h := congrArg (fun z : R ↦ z ^ 2) hflow
    simpa [Fin.sum_univ_three, add_sq, htwo] using h
  simp_rw [doubledTrineUnitWeight_inverse_diagonalBasis,
    Units.val_mul, Units.val_pow_eq_pow_val]
  rw [← Finset.sum_mul, hs, zero_mul]

/-- The canonical doubled-degree character evaluates on the actual three
minimal classes with the units used in the paper. -/
theorem nativeTrineCharacter_diagonalBasis {K : Type} [Field K]
    (lambda : Fin 3 → Kˣ) (i : Fin 3) :
    (nativeTrineCharacter lambda (trineDiagonalBasis i)).toMul =
      chosenTrineUnits lambda i := by
  rw [nativeTrineCharacter_apply]
  simp_rw [nativeTrineDoubleDegrees_diagonalBasis]
  fin_cases i <;>
    norm_num [Fin.prod_univ_three, chosenTrineUnits, div_eq_mul_inv] <;> ac_rfl

/-- The round triangle potential for the canonical native character over
the original field. -/
def nativeRoundTrinePotential {K : Type} [Field K]
    (lambda : Fin 3 → Kˣ) (p : triangle) : K :=
  roundTriangleWeightedCount
    (fun B ↦ ((nativeTrineCharacter lambda B).toMul : K)) p

/-- The actual finite native triangle potential vanishes at every point,
over any characteristic-two field, for reciprocal circulation weights. -/
theorem nativeRoundTrinePotential_eq_zero {K : Type} [Field K] [CharP K 2]
    (lambda : Fin 3 → Kˣ) (hflow : ∑ i, ((lambda i : K)⁻¹) = 0)
    (p : triangle) : nativeRoundTrinePotential lambda p = 0 := by
  apply roundTriangleWeightedCount_eq_zero
  simp_rw [nativeTrineCharacter_diagonalBasis]
  exact (chosenTrineUnits_spec lambda hflow).2.1

end JainFirst.Pairwise
