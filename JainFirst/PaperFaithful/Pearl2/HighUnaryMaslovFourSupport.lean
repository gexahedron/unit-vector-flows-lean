module

public import JainFirst.Floer.Triangle
public import JainFirst.J0TriangleIntersections
import all JainFirst.Floer.Triangle
import all JainFirst.TrineHolomorphicDisc

/-! Relative class and collision restrictions for actual Maslov-four product discs. -/

public noncomputable section

open CategoryTheory Function Metric Set TauCeti
open scoped BigOperators

namespace JainFirst

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1850000

theorem exists_diagonal_add_of_nonneg_of_sum_eq_two (B : IntegralTrineRelativeSecondHomology)
    (hn : ∀ i : Fin 3, 0 ≤ trineIntersection B i) (hS : ∑ i, trineIntersection B i = 2) :
    ∃ i j : Fin 3, B = trineDiagonalBasis i + trineDiagonalBasis j := by
  have hPos : ∃ i : Fin 3, 0 < trineIntersection B i := by
    by_contra! he
    have hzero (i : Fin 3) : trineIntersection B i = 0 := le_antisymm (he i) (hn i)
    simp only [hzero, Finset.sum_const_zero] at hS
    omega
  obtain ⟨i, hi⟩ := hPos
  let C := B - trineDiagonalBasis i
  have hC : trineIntersection C = trineIntersection B - Pi.single i 1 := by
    rw [show C = B - trineDiagonalBasis i from rfl, map_sub, trineIntersection_trineDiagonalBasis]
  have hnC (j : Fin 3) : 0 ≤ trineIntersection C j := by
    rw [hC, Pi.sub_apply, Pi.single_apply]
    by_cases hj : j = i
    · subst j
      simp only [ite_true]
      omega
    · have hn' := hn j
      simpa only [ite_eq_right hj, sub_zero] using hn'
  have hSC : ∑ j, trineIntersection C j = 1 := by
    rw [hC]
    simp only [Pi.sub_apply, Finset.sum_sub_distrib, hS, Finset.sum_pi_single', Finset.mem_univ,
      ite_true]
    norm_num
  obtain ⟨j, hj⟩ := exists_eq_trineDiagonalBasis_of_nonneg_of_sum_eq_one C hnC hSC
  exact ⟨i, j, (sub_eq_iff_eq_add.1 hj).trans (add_comm _ _)⟩

namespace TrineHolomorphicDisc

theorem maslovFour_diagonal_pair (u : TrineHolomorphicDisc) (hμ : trineRelativeMaslov u.relClass = 4) :
    ∃ i j : Fin 3, u.relClass = trineDiagonalBasis i + trineDiagonalBasis j := by
  apply exists_diagonal_add_of_nonneg_of_sum_eq_two u.relClass u.trineIntersection_nonneg
  have h := trineRelativeMaslov_eq_intersection_sum u.relClass
  rw [hμ] at h
  linarith only [h]

/-- If two complementary pairs meet at one source point, all three do. -/
theorem mem_all_diagonalPoints_of_two (u : TrineHolomorphicDisc) {i j : Fin 3} (hij : i ≠ j)
    {z : ℂ} (hi : z ∈ u.diagonalPoints i) (hj : z ∈ u.diagonalPoints j) (k : Fin 3) :
    z ∈ u.diagonalPoints k := by
  refine ⟨hi.1, ?_⟩
  have hi' := hi.2
  have hj' := hj.2
  fin_cases i <;> fin_cases j <;> fin_cases k <;>
    simp_all [diagonalFactors, eq_comm]

/-- A Maslov-four disc cannot have a triple collision. -/
theorem maslovFour_collision_not_triple (u : TrineHolomorphicDisc)
    (hμ : trineRelativeMaslov u.relClass = 4) {z : ℂ} {i j : Fin 3} (hij : i ≠ j)
    (hi : z ∈ u.diagonalPoints i) : z ∉ u.diagonalPoints j := by
  intro hj
  obtain ⟨a, b, hB⟩ := u.maslovFour_diagonal_pair hμ
  obtain ⟨k, hka, hkb⟩ : ∃ k : Fin 3, k ≠ a ∧ k ≠ b := by
    fin_cases a <;> fin_cases b <;> decide
  have hz := u.mem_all_diagonalPoints_of_two hij hi hj k
  have hzero : trineIntersection u.relClass k = 0 := by
    rw [hB, map_add, trineIntersection_trineDiagonalBasis, trineIntersection_trineDiagonalBasis]
    simp [hka, hkb]
  have hAvoid := (u.trineIntersection_eq_zero_iff_avoids_diagonal k).1 hzero z (ball_subset_closedBall hz.1)
  rw [u.diagonalProjection_round] at hAvoid
  exact hAvoid (congrArg OnePoint.homeomorphSphere hz.2)

end TrineHolomorphicDisc

namespace Floer

theorem triangle_product_maslovFour_class_support
    (u : HolomorphicDisc triangleModel triangle triangleProductStructure)
    (hμ : trineRelativeMaslov u.val.relClass = 4) :
    ∃ i j : Fin 3, u.val.relClass = trineDiagonalBasis i + trineDiagonalBasis j := by
  obtain ⟨v, hv⟩ := eqOn_round u.val u.property
  have hp : v.pairMap = u.val.pairMap := by
    apply TopPair.hom_ext_of_fst
    exact TopCat.ext (fun z ↦ hv (TrineHolomorphicDisc.diskComplexParameter_mem z))
  have hB : v.relClass = u.val.relClass := by
    rw [TrineHolomorphicDisc.relClass, hp, Disc.relClass, complexOrientedDiskClass_eq_neg_standard, map_neg]
    rfl
  simpa only [hB] using v.maslovFour_diagonal_pair (hB.symm ▸ hμ)

end Floer
end JainFirst
