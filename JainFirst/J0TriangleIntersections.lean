module

public import JainFirst.Floer.Triangle

/-!
# The unique diagonal collision of a Maslov-two product-holomorphic triangle disc

Positivity identifies the class with one diagonal basis vector. Its intersection sum
then has exactly one term, of order one; the two other coincidence sets are empty.
These statements concern every disc in the product structure, without a simplicity
assumption. They supply the divisor part of the proposed meromorphic-frame argument.

The last declarations record the already established minimal Maslov number four of
the antidiagonal, including exclusion of Maslov-two relative classes.
-/

public noncomputable section

open CategoryTheory Metric Set TauCeti
open scoped BigOperators

namespace JainFirst

namespace TrineHolomorphicDisc

private theorem intersection_basis (u : TrineHolomorphicDisc) {i : Fin 3}
    (hi : u.relClass = trineDiagonalBasis i) (j : Fin 3) :
    trineIntersection u.relClass j = if j = i then 1 else 0 := by
  rw [hi, trineIntersection_trineDiagonalBasis]
  simp [Pi.single_apply]

/-- A disc in a positive diagonal basis class avoids each of the other two diagonals. -/
theorem diagonalPoints_eq_empty_of_basis (u : TrineHolomorphicDisc) {i j : Fin 3}
    (hi : u.relClass = trineDiagonalBasis i) (hji : j ≠ i) :
    u.diagonalPoints j = ∅ := by
  have hz : trineIntersection u.relClass j = 0 := by
    rw [intersection_basis u hi, ite_eq_right hji]
  have ha := (u.trineIntersection_eq_zero_iff_avoids_diagonal j).1 hz
  apply Set.eq_empty_iff_forall_notMem.2
  intro z hz
  have hn := ha z (ball_subset_closedBall hz.1)
  rw [u.diagonalProjection_round] at hn
  exact hn (congrArg OnePoint.homeomorphSphere hz.2)

/-- In a positive diagonal basis class there is exactly one coincidence point, and its
analytic intersection multiplicity is one. -/
theorem exists_unique_simple_diagonalPoint_of_basis (u : TrineHolomorphicDisc) {i : Fin 3}
    (hi : u.relClass = trineDiagonalBasis i) :
    ∃ a ∈ u.diagonalPoints i,
      u.diagonalMultiplicity i a = 1 ∧ u.diagonalPoints i = {a} := by
  classical
  let s := (u.finite_diagonalPoints i).toFinset
  have hs : ∑ z ∈ s, (u.diagonalMultiplicity i z : ℤ) = 1 := by
    rw [← u.trineIntersection_eq_sum_diagonalMultiplicity, intersection_basis u hi,
      ite_eq_left rfl]
  have hne : s.Nonempty := by
    by_contra hn
    have he := Finset.not_nonempty_iff_eq_empty.1 hn
    simp [he] at hs
  obtain ⟨a, ha⟩ := hne
  have ham : a ∈ u.diagonalPoints i := (u.finite_diagonalPoints i).mem_toFinset.1 ha
  have hle : (u.diagonalMultiplicity i a : ℤ) ≤ 1 := by
    rw [← hs]
    exact Finset.single_le_sum (fun z _ ↦ Int.natCast_nonneg _) ha
  have hmul : u.diagonalMultiplicity i a = 1 := by
    have hp := u.one_le_diagonalMultiplicity i ham
    omega
  have hrest : ∑ z ∈ s.erase a, (u.diagonalMultiplicity i z : ℤ) = 0 := by
    have he := Finset.sum_erase_add s (fun z ↦ (u.diagonalMultiplicity i z : ℤ)) ha
    rw [hs, hmul] at he
    omega
  refine ⟨a, ham, hmul, Set.Subset.antisymm (fun z hz ↦ ?_) ?_⟩
  · have hza : z = a := by
      by_contra hza
      have he : z ∈ s.erase a := Finset.mem_erase.2
        ⟨hza, (u.finite_diagonalPoints i).mem_toFinset.2 hz⟩
      have hb : (u.diagonalMultiplicity i z : ℤ) ≤ 0 := by
        rw [← hrest]
        exact Finset.single_le_sum (fun w _ ↦ Int.natCast_nonneg _) he
      have hp := u.one_le_diagonalMultiplicity i hz
      omega
    exact Set.mem_singleton_iff.2 hza
  · exact Set.singleton_subset_iff.2 ham

/-- Every Maslov-two disc in the product structure has one simple diagonal collision
in total. The statement includes the class and the absence of the other collisions. -/
theorem maslovTwo_unique_simple_collision (u : TrineHolomorphicDisc)
    (hμ : trineRelativeMaslov u.relClass = 2) :
    ∃ (i : Fin 3) (a : ℂ),
      u.relClass = trineDiagonalBasis i ∧ a ∈ ball 0 1 ∧
      u.diagonalPoints i = {a} ∧ u.diagonalMultiplicity i a = 1 ∧
      ∀ j, j ≠ i → u.diagonalPoints j = ∅ := by
  have hsum : ∑ i, trineIntersection u.relClass i = 1 := by
    apply mul_left_cancel₀ (show (2 : ℤ) ≠ 0 by norm_num)
    rw [← trineRelativeMaslov_eq_intersection_sum]
    exact hμ
  obtain ⟨i, hi⟩ := u.exists_relClass_eq_trineDiagonalBasis hsum
  obtain ⟨a, ha, hmul, he⟩ := u.exists_unique_simple_diagonalPoint_of_basis hi
  exact ⟨i, a, hi, ha.1, he, hmul, fun j hj ↦ u.diagonalPoints_eq_empty_of_basis hi hj⟩

end TrineHolomorphicDisc

/-- There are no antidiagonal relative homology classes of Maslov index two. -/
theorem antidiagonalRelativeMaslov_ne_two
    (B : ↥(antidiagonalPair.singularHomology (ModuleCat.of ℤ ℤ) 2)) :
    antidiagonalRelativeMaslov B ≠ 2 := by
  have h := four_dvd_antidiagonalRelativeMaslov B
  intro he
  rw [he] at h
  norm_num at h

/-- Four is the least positive Maslov value, and it is attained at every basepoint
by the actual relative homotopy generator. -/
theorem antidiagonal_minimalMaslov_four (b : antidiagonalGraph) :
    (∀ B : ↥(antidiagonalPair.singularHomology (ModuleCat.of ℤ ℤ) 2),
      0 < antidiagonalRelativeMaslov B → 4 ≤ antidiagonalRelativeMaslov B) ∧
      antidiagonalRelativeMaslov
        (antidiagonalRelativeHurewicz b (antidiagonalRelativePiTwoGenerator b)) = 4 := by
  refine ⟨fun B hB ↦ ?_, antidiagonalRelativeMaslov_hurewicz_generator b⟩
  exact Int.le_of_dvd hB (four_dvd_antidiagonalRelativeMaslov B)

end JainFirst
