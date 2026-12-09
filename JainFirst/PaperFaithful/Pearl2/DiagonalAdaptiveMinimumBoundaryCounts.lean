module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumBoundary
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumBoundary

/-! Exact boundary counts in the actual fixed minimum slot of the same field. -/

public noncomputable section

open scoped Classical

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryOperationSelection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1750000

theorem minimumBroken_class_card (D : Family) (B : IntegralTrineRelativeSecondHomology) :
    Nat.card {a : (withMinimumCollisions D).Broken ![0] 0 //
      (withMinimumCollisions D).brokenClass ![0] 0 a = B} =
      if ∃ i : Fin 3, trineDiagonalBasis i = B then 4 else 0 := by
  obtain ⟨e, he⟩ := minimumClassPreservingGluing D
  let eB : {q : MinimumEnd // minimumEndClass q = B} ≃
      {a : (withMinimumCollisions D).Broken ![0] 0 // (withMinimumCollisions D).brokenClass ![0] 0 a = B} :=
    e.subtypeEquiv (fun q ↦ by rw [he q])
  rw [← Nat.card_congr eB]
  by_cases hB : ∃ i : Fin 3, trineDiagonalBasis i = B
  · rw [ite_eq_left hB]
    obtain ⟨i, hi⟩ := hB
    let eE : PhysicalEnds ≃ Bool ⊕ Bool := Equiv.sumCongr (sectorTail i).symm (Equiv.refl _)
    exact (Nat.card_congr ((diagonalEnds i hi).trans eE)).trans (by simp)
  · rw [ite_eq_right hB]
    let : IsEmpty {q : MinimumEnd // minimumEndClass q = B} := ⟨fun q ↦ hB ⟨q.val.1, q.property⟩⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

theorem minimumBroken_class_even (D : Family) (B : IntegralTrineRelativeSecondHomology) :
    Even (Nat.card {a : (withMinimumCollisions D).Broken ![0] 0 //
      (withMinimumCollisions D).brokenClass ![0] 0 a = B}) := by
  rw [minimumBroken_class_card]
  split <;> decide

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
