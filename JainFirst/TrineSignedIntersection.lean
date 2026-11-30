module

public import JainFirst.TrineCapDegree
public import JainFirst.TrineDiscBasis
public import JainFirst.TrineEquatorReflection

/-!
# The exact sign of the trine disc intersections

The standard disk generator used for `trineDiscClass` has diagonal coefficient
`-1` in the sphere basis. The classes with diagonal degree `+1` therefore use
the opposite disk generator.
-/

public noncomputable section

open CategoryTheory

namespace JainFirst

local notation "intCoeffs" => ModuleCat.of ℤ ℤ

/-- The diagonal degree of the standard affine trine disk generator is minus one. -/
theorem trineDiscClass_primary_diagonal_eq_neg :
    trineDiscClass ≫ TopPair.singularHomologyMap (trineDiagonalPairMap 0) intCoeffs 2 ≫
      diagonalRelativeDegree = -𝟙 intCoeffs := by
  let a : ℝ := -(Real.sqrt 3)⁻¹
  have ha : a < 0 := neg_lt_zero.mpr (inv_pos.mpr (Real.sqrt_pos.2 (by norm_num)))
  have haz : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne
  have hs : (-trineDiscScale : ℂ) = (a : ℂ) := by
    simp [a, trineDiscScale]
  rw [trineDiscClass_primary_diagonal_via_local]
  simp only [hs]
  rw [diskAffineLocalMap_degree_eq_equator]
  exact affineRoundSphere_negScale_equator_degree a ha
    (TopPair.Hom.snd (diskToRoundSpherePuncturedPair (a : ℂ) haz))
    (diskToRoundSpherePuncturedPair_snd_value (a : ℂ) haz)

/-- Evaluating the explicit disc class on its own diagonal gives `-1`. -/
theorem trineDiscClass_primary_intersection_eq_neg_one :
    trineIntersection ((trineDiscClass).hom 1) 0 = -1 := by
  change (trineDiscClass ≫ TopPair.singularHomologyMap (trineDiagonalPairMap 0) intCoeffs 2 ≫
    diagonalRelativeDegree).hom 1 = -1
  rw [trineDiscClass_primary_diagonal_eq_neg]
  rfl

/-- The cyclic disc classes have degree minus one on their own diagonal and zero on the others. -/
theorem trineDiscClasses_intersection_eq_neg_single (j : Fin 3) :
    trineIntersection ((trineDiscClasses j).hom 1) = -(Pi.single j 1 : Fin 3 → ℤ) := by
  funext i
  rw [trineIntersection_trineDiscClasses]
  by_cases h : i = j
  · subst i
    rw [sub_self, trineDiscClass_primary_intersection_eq_neg_one]
    simp
  · rw [trineDiscClass_other_intersection (sub_ne_zero.mpr h)]
    simp [h]

/-- The diagonal-oriented classes are represented with the opposite disk generator. -/
theorem trineDiagonalBasis_eq_neg_trineDiscBasis (i : Fin 3) :
    trineDiagonalBasis i = -trineDiscBasis i := by
  apply trineIntersection_bijective.injective
  rw [map_neg, trineIntersection_trineDiagonalBasis, trineDiscBasis_apply,
    trineDiscClasses_intersection_eq_neg_single, neg_neg]

/-- The boundary of each diagonal-oriented disc class is the nonzero class in `ℤ/2`. -/
theorem trineDiagonalBasis_boundary_generator (i : Fin 3) :
    singularHomologyOneIntOfRealProjectiveThree trineHomeomorphRealProjectiveThree
      ((trinePair.singularHomologyδ intCoeffs 2 1).hom (trineDiagonalBasis i)) = 1 := by
  let e := singularHomologyOneIntOfRealProjectiveThree trineHomeomorphRealProjectiveThree
  let δ := (trinePair.singularHomologyδ intCoeffs 2 1).hom
  have h : e (δ ((trineDiscClasses i).hom 1)) = 1 := trineDiscClasses_boundary_generator i
  change e (δ (trineDiagonalBasis i)) = 1
  rw [trineDiagonalBasis_eq_neg_trineDiscBasis, trineDiscBasis_apply, map_neg]
  exact (map_neg e _).trans ((congrArg Neg.neg h).trans (by decide))

end JainFirst
