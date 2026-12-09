module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourModelContacts
public import JainFirst.TrineDiagonalPositivity

/-! Integral class of the actual two-contact trine disc. -/

public noncomputable section

open Set TauCeti
open scoped BigOperators

namespace JainFirst.MixedContactData

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

/-- Both actual labelled simple contacts contribute their signed diagonal
basis classes, and together give the complete integral class of the model. -/
theorem trineDisc_relClass (a : MixedContactData)
    (h : trineMomentCoordinates (riemannTrineToRound a.base) = 0) :
    (a.trineDisc h).relClass = trineDiagonalBasis a.first + trineDiagonalBasis a.second := by
  classical
  let u := a.trineDisc h
  apply trineIntersection_bijective.injective
  funext i
  rw [map_add, trineIntersection_trineDiagonalBasis, trineIntersection_trineDiagonalBasis]
  change trineIntersection u.relClass i = _
  rw [u.trineIntersection_eq_sum_diagonalMultiplicity i]
  by_cases hi : i = a.first
  · subst i
    have hf : (u.finite_diagonalPoints a.first).toFinset = {0} := by
      ext z
      rw [Finite.mem_toFinset, show u.diagonalPoints a.first = {0} from a.trineDisc_firstContact h,
        Finset.mem_singleton, mem_singleton_iff]
    rw [hf, Finset.sum_singleton]
    have hm : u.diagonalMultiplicity a.first 0 = 1 := a.trineDisc_firstContact_simple h
    simp [hm, a.distinct]
  by_cases hj : i = a.second
  · subst i
    have hf : (u.finite_diagonalPoints a.second).toFinset = {(a.root : ℂ)} := by
      ext z
      rw [Finite.mem_toFinset, show u.diagonalPoints a.second = {(a.root : ℂ)} from a.trineDisc_secondContact h,
        Finset.mem_singleton, mem_singleton_iff]
    rw [hf, Finset.sum_singleton]
    have hm : u.diagonalMultiplicity a.second a.root = 1 := a.trineDisc_secondContact_simple h
    simp [hm, a.distinct.symm]
  · have hf : (u.finite_diagonalPoints i).toFinset = ∅ := by
      ext z
      rw [Finite.mem_toFinset, show u.diagonalPoints i = ∅ from a.trineDisc_otherContacts h i hi hj]
      simp
    simp [hf, hi, hj]

end JainFirst.MixedContactData
