module

public import JainFirst.Pairwise.NativeTrineCircleCapGeometry
public import JainFirst.DiagonalIndexCore
import Mathlib.Analysis.Calculus.Deriv.Mul

@[expose] public section

/-! Native diagonal indices and canonical weights of the actual common-circle filling. -/
noncomputable section
open AlgebraicTopology CategoryTheory Metric Set TauCeti WithLp
open scoped BigOperators
namespace JainFirst.Pairwise.NativeTrineWeights
local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The diagonal projection of the native cap is exactly its pair of affine sphere components. -/
theorem commonCircleCap_diagonal_fst (reverse : Bool) (i : Fin 3) (z : TopCat.disk.{0} 2) :
    TopPair.Hom.fst (commonCircleCapPairMap reverse ≫ trineDiagonalPairMap i) z =
      roundSpherePair (capAffineComponent reverse (i + 1))
        (capAffineComponent reverse (i + 2)) (diskComplexParameter z) := by
  rw [TopPair.Hom.fst_comp, trineDiagonalPairMap_fst]
  fin_cases i <;> rfl

/-- The two projected components coincide at precisely the centre of the actual cap. -/
theorem capAffineComponent_eq_iff (reverse : Bool) (i : Fin 3) (z : ℂ) :
    capAffineComponent reverse (i + 1) z = capAffineComponent reverse (i + 2) z ↔ z = 0 := by
  constructor
  · intro h
    have he := OnePoint.coe_injective h
    have hz : (capPhase reverse (i + 1) - capPhase reverse (i + 2)) * z = 0 := by
      rw [sub_mul, he, sub_self]
    exact (mul_eq_zero.mp hz).resolve_left (sub_ne_zero.mpr (capPhase_complement_ne reverse i))
  · rintro rfl
    simp [capAffineComponent]

/-- The actual native sphere chart difference is a nonzero complex linear function. -/
theorem cap_chart_difference (reverse : Bool) (i : Fin 3) (z : ℂ) :
    sphereChartDifference (capAffineComponent reverse (i + 1))
      (capAffineComponent reverse (i + 2)) z =
        fun w => (capPhase reverse (i + 2) - capPhase reverse (i + 1)) * w := by
  funext w
  simp [sphereChartDifference, capAffineComponent]
  ring

/-- Each of the actual cap's diagonal contacts has order one. -/
theorem cap_diagonal_order (reverse : Bool) (i : Fin 3) :
    analyticOrderNatAt (sphereChartDifference (capAffineComponent reverse (i + 1))
      (capAffineComponent reverse (i + 2)) 0) 0 = 1 := by
  rw [cap_chart_difference]
  let c := capPhase reverse (i + 2) - capPhase reverse (i + 1)
  have hc : c ≠ 0 := sub_ne_zero.mpr (capPhase_complement_ne reverse i).symm
  have ha : AnalyticAt ℂ (fun w : ℂ => c * w) 0 := analyticAt_const.mul analyticAt_id
  have hd : HasDerivAt (fun w : ℂ => c * w) c 0 := hasDerivAt_const_mul c
  have hdne : deriv (fun w : ℂ => c * w) 0 ≠ 0 := by
    rw [hd.deriv]
    exact hc
  have h := ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (mul_zero _) hdne
  rw [analyticOrderNatAt, h]
  rfl

/-- The three actual native intersection indices of the common-circle cap are all one. -/
theorem commonCircleCapClass_intersection (reverse : Bool) (i : Fin 3) :
    trineIntersection (commonCircleCapClass reverse) i = 1 := by
  let a := capAffineComponent reverse (i + 1)
  let b := capAffineComponent reverse (i + 2)
  let F := commonCircleCapPairMap reverse ≫ trineDiagonalPairMap i
  have hS : {z | a z = b z} = {0} := Set.ext (capAffineComponent_eq_iff reverse i)
  have hfin : {z | a z = b z}.Finite := hS ▸ finite_singleton _
  have hD : {z | a z = b z} ⊆ ball (0 : ℂ) 1 := hS ▸ singleton_subset_iff.2 (by simp)
  have hA (z : ℂ) : AnalyticAt ℂ (sphereChartDifference a b z) z := by
    change AnalyticAt ℂ (sphereChartDifference (capAffineComponent reverse (i + 1))
      (capAffineComponent reverse (i + 2)) z) z
    rw [cap_chart_difference]
    exact analyticAt_const.mul analyticAt_id
  have h := diagonalRelativeDegree_eq_neg_sum_orders F a b
    (commonCircleCap_diagonal_fst reverse i) hfin hD (fun z _ => hA z)
  have hfin' : hfin.toFinset = {0} := by ext z; simp [hS]
  rw [hfin', Finset.sum_singleton] at h
  change diagonalRelativeDegree
    (TopPair.singularHomologyMap F Zₘ 2 standardDiskClass) =
      -(analyticOrderNatAt (sphereChartDifference (capAffineComponent reverse (i + 1))
        (capAffineComponent reverse (i + 2)) 0) 0 : ℤ) at h
  rw [cap_diagonal_order, Nat.cast_one] at h
  change diagonalRelativeDegree.hom
    ((TopPair.singularHomologyMap (trineDiagonalPairMap i) Zₘ 2).hom
      (-((TopPair.singularHomologyMap (commonCircleCapPairMap reverse) Zₘ 2).hom
        standardDiskClass))) = 1
  rw [map_neg, map_neg]
  have hc := congrArg Neg.neg h
  simpa only [F, TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply, neg_neg] using hc

/-- The actual doubled class of either common cap has projection degrees (1,1,1). -/
theorem commonCircleCapClass_doubleDegrees (reverse : Bool) :
    nativeTrineDoubleDegrees (commonCircleCapClass reverse) = fun _ => 1 := by
  funext i
  rw [nativeTrineDoubleDegrees_eq_intersections, commonCircleCapClass_intersection,
    commonCircleCapClass_intersection, commonCircleCapClass_intersection]
  norm_num

/-- The unnegated standard disk generator has actual diagonal indices minus one. -/
theorem commonCircleStandardCapClass_intersection (reverse : Bool) (i : Fin 3) :
    trineIntersection (commonCircleStandardCapClass reverse) i = -1 := by
  rw [commonCircleStandardCapClass_eq_neg, map_neg]
  change -trineIntersection (commonCircleCapClass reverse) i = -1
  rw [commonCircleCapClass_intersection]

/-- The unnegated standard disk generator has actual doubled projection degrees minus one. -/
theorem commonCircleStandardCapClass_doubleDegrees (reverse : Bool) :
    nativeTrineDoubleDegrees (commonCircleStandardCapClass reverse) = fun _ => -1 := by
  rw [commonCircleStandardCapClass_eq_neg, map_neg, commonCircleCapClass_doubleDegrees]
  rfl

/-- The actual native trine character of the common cap is the product of the three hemisphere weights. -/
theorem nativeTrineCharacter_commonCircleCap {K : Type*} [Field K]
    (lambda : Fin 3 → Kˣ) (reverse : Bool) :
    (nativeTrineCharacter lambda (commonCircleCapClass reverse)).toMul = ∏ i, lambda i := by
  rw [nativeTrineCharacter_apply, commonCircleCapClass_doubleDegrees]
  simp

/-- Reversing the cap convention inverts all three native hemisphere weights. -/
theorem nativeTrineCharacter_commonCircleStandardCap {K : Type*} [Field K]
    (lambda : Fin 3 → Kˣ) (reverse : Bool) :
    (nativeTrineCharacter lambda (commonCircleStandardCapClass reverse)).toMul =
      (∏ i, lambda i)⁻¹ := by
  rw [nativeTrineCharacter_apply, commonCircleStandardCapClass_doubleDegrees]
  simp

/-- The native trine cap weight divided by the product of prescribed hemisphere weights is one. -/
theorem commonCircleCap_weight_ratio {K : Type*} [Field K]
    (lambda : Fin 3 → Kˣ) (reverse : Bool) :
    (nativeTrineCharacter lambda (commonCircleCapClass reverse)).toMul / (∏ i, lambda i) = 1 := by
  rw [nativeTrineCharacter_commonCircleCap]
  simp

end JainFirst.Pairwise.NativeTrineWeights
