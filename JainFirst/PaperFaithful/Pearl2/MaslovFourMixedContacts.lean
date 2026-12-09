module

public import JainFirst.PaperFaithful.Pearl2.HighUnaryMaslovFourSupport

/-! The actual collision divisor of a mixed Maslov-four class. -/

public noncomputable section

open Metric Set TauCeti
open scoped BigOperators

namespace JainFirst.TrineHolomorphicDisc

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem exists_unique_simple_diagonalPoint_of_degree_one (u : TrineHolomorphicDisc) {i : Fin 3}
    (hi : trineIntersection u.relClass i = 1) :
    ∃ a ∈ u.diagonalPoints i,
      u.diagonalMultiplicity i a = 1 ∧ u.diagonalPoints i = {a} := by
  classical
  let s := (u.finite_diagonalPoints i).toFinset
  have hs : ∑ z ∈ s, (u.diagonalMultiplicity i z : ℤ) = 1 := by
    rw [← u.trineIntersection_eq_sum_diagonalMultiplicity, hi]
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

/-- Two distinct diagonal class labels give two distinct simple source
contacts. All other actual diagonal collision loci are empty. -/
theorem distinct_diagonalContacts (u : TrineHolomorphicDisc) {i j : Fin 3} (hij : i ≠ j)
    (hc : u.relClass = trineDiagonalBasis i + trineDiagonalBasis j) :
    ∃ a b : ℂ, a ≠ b ∧ u.diagonalPoints i = {a} ∧ u.diagonalPoints j = {b} ∧
      u.diagonalMultiplicity i a = 1 ∧ u.diagonalMultiplicity j b = 1 ∧
      ∀ k : Fin 3, k ≠ i → k ≠ j → u.diagonalPoints k = ∅ := by
  have hdeg (k : Fin 3) :
      trineIntersection u.relClass k = (if k = i then 1 else 0) + (if k = j then 1 else 0) := by
    rw [hc, map_add, trineIntersection_trineDiagonalBasis, trineIntersection_trineDiagonalBasis]
    simp only [Pi.add_apply, Pi.single_apply]
  have hi := exists_unique_simple_diagonalPoint_of_degree_one u (i := i) (by simp [hdeg, hij])
  have hj := exists_unique_simple_diagonalPoint_of_degree_one u (i := j) (by simp [hdeg, hij.symm])
  obtain ⟨a, ha, ham, haS⟩ := hi
  obtain ⟨b, hb, hbm, hbS⟩ := hj
  have hμ : trineRelativeMaslov u.relClass = 4 := by
    rw [hc, map_add, trineRelativeMaslov_diagonalBasis, trineRelativeMaslov_diagonalBasis]
    norm_num
  refine ⟨a, b, fun he ↦ u.maslovFour_collision_not_triple hμ hij ha (he.symm ▸ hb),
    haS, hbS, ham, hbm, fun k hki hkj ↦ ?_⟩
  have hz : trineIntersection u.relClass k = 0 := by simp [hdeg, hki, hkj]
  have hAvoid := (u.trineIntersection_eq_zero_iff_avoids_diagonal k).1 hz
  apply Set.eq_empty_iff_forall_notMem.2
  intro z hz'
  have h := hAvoid z (ball_subset_closedBall hz'.1)
  rw [u.diagonalProjection_round] at h
  exact h (congrArg OnePoint.homeomorphSphere hz'.2)

end JainFirst.TrineHolomorphicDisc
