module

public import JainFirst.J0TriangleEvaluation
public import JainFirst.J0ProductDiscs
public import Mathlib.Algebra.Order.Ring.Int
import all JainFirst.Floer.Triangle

/-!
# Product-structure support for vertex disc classes

The existing positivity theorem applies to every triangle factor. A family with total
Maslov index two has one diagonal class in one factor, and zero relative class in each
other factor. This class statement does not assert that a zero-class factor map is constant.
-/

public noncomputable section

open CategoryTheory Function Set TauCeti
open scoped BigOperators ContDiff Manifold

namespace JainFirst.Floer.V4

set_option backward.isDefEq.respectTransparency false

private theorem exists_triangleComplexClass
    (u : HolomorphicDisc triangleModel triangle triangleProductStructure) :
    ∃ v : TrineHolomorphicDisc, v.relClass = u.val.relClass := by
  obtain ⟨v, hv⟩ := eqOn_round u.val u.property
  have hp : v.pairMap = u.val.pairMap := by
    apply TopPair.hom_ext_of_fst
    exact TopCat.ext (fun z ↦ hv (TrineHolomorphicDisc.diskComplexParameter_mem z))
  refine ⟨v, ?_⟩
  rw [TrineHolomorphicDisc.relClass, hp, Disc.relClass,
    complexOrientedDiskClass_eq_neg_standard, map_neg]
  rfl

/-- Every actual `J₀` triangle disc has nonnegative integral diagonal intersections. -/
theorem triangleProduct_intersection_nonneg
    (u : HolomorphicDisc triangleModel triangle triangleProductStructure) (i : Fin 3) :
    0 ≤ trineIntersection u.val.relClass i := by
  obtain ⟨v, hv⟩ := exists_triangleComplexClass u
  rw [← hv]
  exact v.trineIntersection_nonneg i

/-- The actual Maslov index of every `J₀` triangle disc is nonnegative. -/
theorem triangleProduct_maslov_nonneg
    (u : HolomorphicDisc triangleModel triangle triangleProductStructure) :
    0 ≤ trineRelativeMaslov u.val.relClass := by
  rw [trineRelativeMaslov_eq_intersection_sum]
  exact mul_nonneg (by norm_num)
    (Finset.sum_nonneg fun i _ ↦ triangleProduct_intersection_nonneg u i)

/-- A zero-index triangle disc has zero relative class, by positivity and the basis theorem. -/
theorem triangleProduct_relClass_eq_zero_of_maslov_eq_zero
    (u : HolomorphicDisc triangleModel triangle triangleProductStructure)
    (hμ : trineRelativeMaslov u.val.relClass = 0) : u.val.relClass = 0 := by
  have hs : ∑ i, trineIntersection u.val.relClass i = 0 := by
    rw [trineRelativeMaslov_eq_intersection_sum] at hμ
    change (2 : ℤ) * (∑ i, trineIntersection u.val.relClass i) = 0 at hμ
    omega
  apply trineIntersection_bijective.injective
  rw [map_zero]
  funext i
  apply le_antisymm _ (triangleProduct_intersection_nonneg u i)
  have h := Finset.single_le_sum (f := fun j ↦ trineIntersection u.val.relClass j)
    (fun j _ ↦ triangleProduct_intersection_nonneg u j) (Finset.mem_univ i)
  rwa [hs] at h

/-- A Maslov-two family of actual triangle factor discs has one diagonal class and
zero class in every other factor. All positivity and support premises are discharged. -/
theorem triangleProduct_maslovTwo_family_support {ι : Type*} [Fintype ι]
    (u : ι → HolomorphicDisc triangleModel triangle triangleProductStructure)
    (hμ : ∑ v, trineRelativeMaslov (u v).val.relClass = 2) :
    ∃ v i, (u v).val.relClass = trineDiagonalBasis i ∧
      ∀ w, w ≠ v → (u w).val.relClass = 0 := by
  obtain ⟨v, hv, hw⟩ := maslovTwo_unique_active_index
    (fun v ↦ (trineRelativeMaslov (u v).val.relClass : ℤ))
    (fun v ↦ triangleProduct_maslov_nonneg (u v)) (fun v hpos ↦
      (Int.two_le_iff_pos_of_even (trineRelativeMaslov_even (u v).val.relClass)).2 hpos) hμ
  obtain ⟨i, hi⟩ := triangle_product_maslovTwo_support (u v) hv
  exact ⟨v, i, hi, fun w h ↦
    triangleProduct_relClass_eq_zero_of_maslov_eq_zero (u w) (hw w h)⟩

end JainFirst.Floer.V4
