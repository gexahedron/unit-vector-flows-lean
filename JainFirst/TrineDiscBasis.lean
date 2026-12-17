module

public import JainFirst.DiscIntersection
public import JainFirst.TrineIntersectionSphere
public import JainFirst.TrineRelativeBasis
import Mathlib.Tactic.FinCases

/-!
# The relative homology basis of the trine discs

The three geometric disc classes form an integral basis. Each has an
intersection vector supported on its own diagonal with the same unit value.
-/

public noncomputable section

open CategoryTheory

namespace JainFirst

local notation "intCoeffs" => ModuleCat.of ℤ ℤ

/-- The intersection with the corresponding diagonal is the same integral unit
for all three rotated discs. -/
theorem exists_trineDiscIntersection_unit :
    ∃ ε : ℤˣ, ∀ j : Fin 3,
      trineIntersection ((trineDiscClasses j).hom 1) = (ε : ℤ) • Pi.single j 1 := by
  obtain ⟨ε, he⟩ := trineDiscClass_primary_intersection_isUnit
  refine ⟨ε, fun j => ?_⟩
  funext i
  rw [trineIntersection_trineDiscClasses]
  by_cases h : i = j
  · subst i
    rw [sub_self, ← he]
    simp
  · rw [trineDiscClass_other_intersection (sub_ne_zero.mpr h)]
    simp [h]

/-- The diagonal degrees are integral coordinates on the actual trine pair. -/
theorem trineIntersection_bijective : Function.Bijective trineIntersection := by
  obtain ⟨ε, hε⟩ := exists_trineDiscIntersection_unit
  let p := roundTrineDisc 0
  exact trineRelativeIntersection_bijective p trineIntersection (fun _ => ε)
    (trineIntersection_singularHomologyπ p) hε

/-- The integral coordinates of the three diagonals as a linear equivalence. -/
def trineIntersectionEquiv : IntegralTrineRelativeSecondHomology ≃ₗ[ℤ] (Fin 3 → ℤ) :=
  LinearEquiv.ofBijective trineIntersection trineIntersection_bijective

/-- The basis oriented to have intersection degree one on its corresponding diagonal. -/
def trineDiagonalBasis : Module.Basis (Fin 3) ℤ IntegralTrineRelativeSecondHomology :=
  (Pi.basisFun ℤ (Fin 3)).map trineIntersectionEquiv.symm

/-- Each diagonal-oriented basis vector has the corresponding standard intersection vector. -/
@[simp]
theorem trineIntersection_trineDiagonalBasis (i : Fin 3) :
    trineIntersection (trineDiagonalBasis i) = Pi.single i 1 := by
  change trineIntersection (trineIntersectionEquiv.symm ((Pi.basisFun ℤ (Fin 3)) i)) = _
  rw [Pi.basisFun_apply]
  exact trineIntersectionEquiv.apply_symm_apply _

/-- The image of each oriented factor sphere is the sum of the two other diagonal-oriented
basis vectors. -/
theorem trineSphereFactorClass_eq_add_diagonalBasis (p : TrineProduct) (i : Fin 3) :
    (trinePair.singularHomologyπ intCoeffs 2).hom (trineSphereFactorClass p i) =
      trineDiagonalBasis (i + 1) + trineDiagonalBasis (i + 2) := by
  apply trineIntersection_bijective.injective
  rw [trineIntersection_singularHomologyπ, trineSecondHomologyCoordinates_factorClass,
    map_add, trineIntersection_trineDiagonalBasis, trineIntersection_trineDiagonalBasis]
  funext j
  fin_cases i <;> fin_cases j <;> decide

/-- A class with nonnegative diagonal degrees of sum one is one of the diagonal-oriented
disc classes. -/
theorem exists_eq_trineDiagonalBasis_of_nonneg_of_sum_eq_one
    (a : IntegralTrineRelativeSecondHomology) (hnonneg : ∀ i, 0 ≤ trineIntersection a i)
    (hsum : ∑ i, trineIntersection a i = 1) : ∃ i, a = trineDiagonalBasis i := by
  let n := trineIntersection a
  have hex : ∃ i, n i ≠ 0 := by
    by_contra! h
    change ∑ i, n i = 1 at hsum
    simp [h] at hsum
  obtain ⟨i, hi⟩ := hex
  have hle : n i ≤ 1 := hsum ▸ Finset.single_le_sum (f := n)
    (fun j _ => hnonneg j) (Finset.mem_univ i)
  have hi' : n i = 1 := by
    have hpos : 0 ≤ n i := hnonneg i
    omega
  refine ⟨i, trineIntersection_bijective.injective ?_⟩
  rw [trineIntersection_trineDiagonalBasis]
  funext j
  by_cases hij : j = i
  · subst j
    simpa using hi'
  · have hji : n j + n i ≤ 1 := by
      calc
        n j + n i = ∑ k ∈ ({j, i} : Finset (Fin 3)), n k := by simp [hij]
        _ ≤ ∑ k, n k := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
          (fun k _ _ => hnonneg k)
        _ = 1 := hsum
    have hj : n j = 0 := by
      have hpos : 0 ≤ n j := hnonneg j
      omega
    simpa [hij] using hj

/-- The integral relative homology basis whose vectors are the three oriented disc classes. -/
def trineDiscBasis : Module.Basis (Fin 3) ℤ IntegralTrineRelativeSecondHomology :=
  let p := roundTrineDisc 0
  trineRelativeHomologyBasis p trineIntersection (fun _ => exists_trineDiscIntersection_unit.choose)
    (trineIntersection_singularHomologyπ p) exists_trineDiscIntersection_unit.choose_spec

/-- The basis uses the actual geometric disc classes. -/
@[simp]
theorem trineDiscBasis_apply (i : Fin 3) : trineDiscBasis i = (trineDiscClasses i).hom 1 := by
  rw [trineDiscBasis, trineRelativeHomologyBasis_apply]

/-- Up to the common orientation sign, each factor sphere is the sum of the other two
disc classes in relative homology. -/
theorem signed_trineSphereFactorClass_eq_add_discs :
    ∃ ε : ℤˣ, ∀ (p : TrineProduct) (i : Fin 3),
      ε • (trinePair.singularHomologyπ intCoeffs 2).hom (trineSphereFactorClass p i) =
        trineDiscBasis (i + 1) + trineDiscBasis (i + 2) := by
  obtain ⟨ε, hε⟩ := exists_trineDiscIntersection_unit
  refine ⟨ε, fun p i => trineIntersection_bijective.injective ?_⟩
  rw [map_zsmul_unit, map_add, trineDiscBasis_apply, trineDiscBasis_apply, hε, hε,
    trineIntersection_singularHomologyπ, trineSecondHomologyCoordinates_factorClass, ← smul_add]
  have h : sphereIntersections (Pi.single i 1) =
      (Pi.single (i + 1) 1 + Pi.single (i + 2) 1 : Fin 3 → ℤ) := by
    funext j
    fin_cases i <;> fin_cases j <;> decide
  rw [h, Units.smul_def]

end JainFirst
