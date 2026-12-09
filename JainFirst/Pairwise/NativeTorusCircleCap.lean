module

public import JainFirst.Pairwise.NativeTorusPoleDegrees
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! The same continuous common-circle filling defines relative classes for both
native boundary conditions, and their constructed characters have equal value. -/

@[expose] public noncomputable section

open AlgebraicTopology CategoryTheory Metric Set TauCeti WithLp
open scoped BigOperators

namespace JainFirst.Pairwise.NativeTorusWeights

open NativeTrineWeights
local notation "Zₘ" => ModuleCat.of ℤ ℤ

/-- The actual common-circle disk, now with its boundary in the actual native torus. -/
def commonCircleTorusCapPairMap (reverse : Bool) :
    diskBoundaryPair.{0} 2 ⟶ nativeTorusPair := by
  let f := (commonCircleCap reverse).comp diskComplexParameter
  let g := f.comp (TopCat.diskBoundaryInclusion 2).hom
  have hg (w : TopCat.diskBoundary.{0} 2) : g w ∈ nativeTorus :=
    fun i => commonCircleCap_boundary_equator reverse _
      (norm_diskComplexParameter_boundary w) i
  exact TopPair.ofHom (TopCat.ofHom f)
    (TopCat.ofHom ⟨fun w => ⟨g w, hg w⟩, g.continuous.subtype_mk hg⟩) (by ext; rfl)

/-- The two pair maps use exactly the same ambient disk, not just homotopic fillings. -/
theorem commonCircleCap_ambient_eq (reverse : Bool) :
    TopPair.Hom.fst (commonCircleTorusCapPairMap reverse) =
      TopPair.Hom.fst (commonCircleCapPairMap reverse) := rfl

/-- The actual torus relative class of the complex-oriented common-circle cap. -/
def commonCircleTorusCapClass (reverse : Bool) : NativeTorusH₂ :=
  (TopPair.singularHomologyMap (commonCircleTorusCapPairMap reverse) Zₘ 2).hom
    complexOrientedDiskClass

private def poleAffine (b : Bool) : C(ℂ, OnePoint ℂ) :=
  .const _ (if b then OnePoint.infty else ((0 : ℂ) : OnePoint ℂ))

private theorem cap_pole_fst (reverse : Bool) (i : Fin 3) (b : Bool)
    (z : TopCat.disk.{0} 2) :
    TopPair.Hom.fst (commonCircleTorusCapPairMap reverse ≫ nativeTorusPolePairMap i b) z =
      roundSpherePair (poleAffine b) (capAffineComponent reverse i) (diskComplexParameter z) := by
  rw [TopPair.Hom.fst_comp, nativeTorusPolePairMap_fst]
  change (nativePole b, trineSphereProjection i (commonCircleCap reverse (diskComplexParameter z))) = _
  cases b <;> fin_cases i <;> rfl

private theorem capPhase_ne_zero (reverse : Bool) (i : Fin 3) : capPhase reverse i ≠ 0 := by
  intro h
  have := capPhase_normSq reverse i
  rw [h] at this
  norm_num at this

private theorem cap_south_eq_iff (reverse : Bool) (i : Fin 3) (z : ℂ) :
    poleAffine false z = capAffineComponent reverse i z ↔ z = 0 := by
  change ((0 : ℂ) : OnePoint ℂ) = ((capPhase reverse i * z : ℂ) : OnePoint ℂ) ↔ _
  rw [OnePoint.coe_injective.eq_iff]
  exact ⟨fun h => (mul_eq_zero.mp h.symm).resolve_left (capPhase_ne_zero reverse i),
    fun h => by rw [h, mul_zero]⟩

private theorem cap_south_chart (reverse : Bool) (i : Fin 3) (z : ℂ) :
    sphereChartDifference (poleAffine false) (capAffineComponent reverse i) z =
      fun w => capPhase reverse i * w := by
  funext w
  simp [sphereChartDifference, poleAffine, capAffineComponent]

private theorem cap_south_order (reverse : Bool) (i : Fin 3) :
    analyticOrderNatAt
      (sphereChartDifference (poleAffine false) (capAffineComponent reverse i) 0) 0 = 1 := by
  rw [cap_south_chart]
  let c := capPhase reverse i
  have ha : AnalyticAt ℂ (fun w : ℂ => c * w) 0 := analyticAt_const.mul analyticAt_id
  have hd : HasDerivAt (fun w : ℂ => c * w) c 0 := hasDerivAt_const_mul c
  have hdne : deriv (fun w : ℂ => c * w) 0 ≠ 0 := by
    rw [hd.deriv]
    exact capPhase_ne_zero reverse i
  have h := ha.analyticOrderAt_eq_one_of_zero_deriv_ne_zero (mul_zero _) hdne
  rw [analyticOrderNatAt, h]
  rfl

/-- Each sphere component of the same cap meets the south pole once positively. -/
theorem commonCircleTorusCapClass_southDegree (reverse : Bool) (i : Fin 3) :
    nativeTorusPoleDegree i false (commonCircleTorusCapClass reverse) = 1 := by
  let a := poleAffine false
  let b := capAffineComponent reverse i
  let F := commonCircleTorusCapPairMap reverse ≫ nativeTorusPolePairMap i false
  have hS : {z | a z = b z} = {0} := Set.ext (cap_south_eq_iff reverse i)
  have hfin : {z | a z = b z}.Finite := hS ▸ finite_singleton _
  have hD : {z | a z = b z} ⊆ ball (0 : ℂ) 1 := hS ▸ singleton_subset_iff.2 (by simp)
  have hA (z : ℂ) : AnalyticAt ℂ (sphereChartDifference a b z) z := by
    change AnalyticAt ℂ (sphereChartDifference (poleAffine false) (capAffineComponent reverse i) z) z
    rw [cap_south_chart]
    exact analyticAt_const.mul analyticAt_id
  have h := diagonalRelativeDegree_eq_neg_sum_orders F a b
    (cap_pole_fst reverse i false) hfin hD (fun z _ => hA z)
  have hfin' : hfin.toFinset = {0} := by ext z; simp [hS]
  rw [hfin', Finset.sum_singleton] at h
  change diagonalRelativeDegree
    (TopPair.singularHomologyMap F Zₘ 2 standardDiskClass) =
      -(analyticOrderNatAt
        (sphereChartDifference (poleAffine false) (capAffineComponent reverse i) 0) 0 : ℤ) at h
  rw [cap_south_order, Nat.cast_one] at h
  change diagonalRelativeDegree.hom
    ((TopPair.singularHomologyMap (nativeTorusPolePairMap i false) Zₘ 2).hom
      ((TopPair.singularHomologyMap (commonCircleTorusCapPairMap reverse) Zₘ 2).hom
        complexOrientedDiskClass)) = 1
  rw [complexOrientedDiskClass_eq_neg_standard, map_neg, map_neg, map_neg]
  have hc := congrArg Neg.neg h
  simpa only [F, standardDiskClass, TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply, neg_neg] using hc

/-- Each sphere component of the same cap avoids the north pole. -/
theorem commonCircleTorusCapClass_northDegree (reverse : Bool) (i : Fin 3) :
    nativeTorusPoleDegree i true (commonCircleTorusCapClass reverse) = 0 := by
  let a := poleAffine true
  let b := capAffineComponent reverse i
  let F := commonCircleTorusCapPairMap reverse ≫ nativeTorusPolePairMap i true
  have hS : {z | a z = b z} = ∅ := by
    ext z
    simp [a, b, poleAffine, capAffineComponent]
  have hfin : {z | a z = b z}.Finite := hS ▸ finite_empty
  have hD : {z | a z = b z} ⊆ ball (0 : ℂ) 1 := hS ▸ empty_subset _
  have h := diagonalRelativeDegree_eq_neg_sum_orders F a b
    (cap_pole_fst reverse i true) hfin hD (by intro z hz; simp_all)
  have hfin' : hfin.toFinset = ∅ := by ext z; simp [hS]
  rw [hfin', Finset.sum_empty, neg_zero] at h
  change diagonalRelativeDegree.hom
    ((TopPair.singularHomologyMap (nativeTorusPolePairMap i true) Zₘ 2).hom
      ((TopPair.singularHomologyMap (commonCircleTorusCapPairMap reverse) Zₘ 2).hom
        complexOrientedDiskClass)) = 0
  rw [complexOrientedDiskClass_eq_neg_standard, map_neg, map_neg, map_neg]
  have hc := congrArg Neg.neg h
  simpa only [F, standardDiskClass, TopPair.singularHomologyMap_comp, ConcreteCategory.comp_apply, neg_zero] using hc

/-- The torus relative character uses exponent one in every factor of this cap. -/
theorem commonCircleTorusCapClass_degrees (reverse : Bool) :
    nativeTorusDegrees (commonCircleTorusCapClass reverse) = fun _ => 1 := by
  funext i
  rw [nativeTorusDegrees_apply, commonCircleTorusCapClass_southDegree,
    commonCircleTorusCapClass_northDegree, add_zero]

/-- Evaluation of the constructed native torus character on the actual cap. -/
theorem nativeTorusCharacter_commonCircleCap {K : Type*} [Field K]
    (lambda : Fin 3 → Kˣ) (reverse : Bool) :
    (nativeTorusCharacter lambda (commonCircleTorusCapClass reverse)).toMul =
      ∏ i, lambda i := by
  rw [nativeTorusCharacter_apply, commonCircleTorusCapClass_degrees]
  simp

/-- The constructed native trine and torus characters agree on the very same oriented filling. -/
theorem nativeCharacters_commonCircleCap_eq {K : Type*} [Field K]
    (lambda : Fin 3 → Kˣ) (reverse : Bool) :
    nativeTrineCharacter lambda (commonCircleCapClass reverse) =
      nativeTorusCharacter lambda (commonCircleTorusCapClass reverse) := by
  apply Additive.toMul.injective
  rw [nativeTrineCharacter_commonCircleCap, nativeTorusCharacter_commonCircleCap]

/-- The actual trine-to-torus cap-weight ratio is one for both common circles. -/
theorem nativeCommonCircleCap_weight_ratio {K : Type*} [Field K]
    (lambda : Fin 3 → Kˣ) (reverse : Bool) :
    (nativeTrineCharacter lambda (commonCircleCapClass reverse)).toMul /
      (nativeTorusCharacter lambda (commonCircleTorusCapClass reverse)).toMul = 1 := by
  rw [nativeCharacters_commonCircleCap_eq]
  simp

end JainFirst.Pairwise.NativeTorusWeights
