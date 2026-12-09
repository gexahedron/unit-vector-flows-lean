module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryBrokenExhaustion
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryLocalBoundaryRealization
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryLocalBoundaryRealization
import all JainFirst.PaperFaithful.Pearl.FiniteCounts

/-!
# The complete boundary comparison in the minimum unary slot

The existing compactification and gluing contracts hold in this fixed
slot with the given complement's rigid index and actual disc accounting.
The whole broken fibre has four ends in each diagonal class.
-/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer
open scoped Classical

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

open FirstUnaryOperationSelection MorseCarriers
open Pearl (OperationFamily)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

/-- The geometric local ends and the entire selected broken carrier in
the minimum unary slot have the same actual configurations and classes. -/
theorem minimumUnaryCompleteClassPreservingGluing (D : Family)
    (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (hindex : D.RigidIndex FloerCountData.trinePearlDegree trineRelativeMaslov.hom.toAddMonoidHom)
    (hclass : OperationFamily.DiscClassAccounting D discs) :
    PSS.ClassPreservingGluing (minimumLocalEndClass D discs)
      ((withCollisionEntries D discs).brokenClass ![0] 0) := by
  have hs : Surjective (minimumLocalEndToBroken D discs) := by
    intro q
    obtain ⟨i, a, ha⟩ := actual_minimum_unary_broken_exhaustive D discs hindex hclass q
    exact ⟨⟨i, q, a, ha⟩, rfl⟩
  refine ⟨Equiv.ofBijective _ ⟨minimumLocalEndToBroken_injective D discs, hs⟩, fun a ↦ ?_⟩
  exact (minimumLocalEndToBroken_class D discs a).symm

/-- The minimum unary slot supplies the same pair of proofs consumed by
`BoundaryRealization`: the actual compactification and exhaustive gluing. -/
theorem minimumUnaryCompleteBoundaryRealization (D : Family)
    (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (hindex : D.RigidIndex FloerCountData.trinePearlDegree trineRelativeMaslov.hom.toAddMonoidHom)
    (hclass : OperationFamily.DiscClassAccounting D discs) :
    PSS.BoundaryCompactification MinimumLocalInterior (minimumLocalEndClass D discs) ∧
      PSS.ClassPreservingGluing (minimumLocalEndClass D discs)
        ((withCollisionEntries D discs).brokenClass ![0] 0) :=
  ⟨minimumLocalBoundaryCompactification D discs,
    minimumUnaryCompleteClassPreservingGluing D discs hindex hclass⟩

/-- The complete class count in the selected minimum unary broken fibre. -/
theorem minimumUnaryCompleteBoundary_card (D : Family)
    (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (hindex : D.RigidIndex FloerCountData.trinePearlDegree trineRelativeMaslov.hom.toAddMonoidHom)
    (hclass : OperationFamily.DiscClassAccounting D discs)
    (B : IntegralTrineRelativeSecondHomology) :
    Nat.card {u : (withCollisionEntries D discs).Broken ![0] 0 //
      (withCollisionEntries D discs).brokenClass ![0] 0 u = B} =
      if ∃ i : Fin 3, trineDiagonalBasis i = B then 4 else 0 := by
  obtain ⟨e, he⟩ := minimumUnaryCompleteClassPreservingGluing D discs hindex hclass
  let eB : {a : MinimumLocalEnds D discs // minimumLocalEndClass D discs a = B} ≃
      {u : (withCollisionEntries D discs).Broken ![0] 0 //
        (withCollisionEntries D discs).brokenClass ![0] 0 u = B} :=
    e.subtypeEquiv (fun a ↦ by rw [he a])
  rw [← Nat.card_congr eB]
  by_cases hB : ∃ i : Fin 3, trineDiagonalBasis i = B
  · rw [ite_eq_left hB]
    obtain ⟨i, hi⟩ := hB
    exact (Nat.card_congr (diagonalEndEquiv D discs i hi)).trans (selected_local_unary_end_count D discs i)
  · rw [ite_eq_right hB]
    let : IsEmpty {a : MinimumLocalEnds D discs // minimumLocalEndClass D discs a = B} :=
      ⟨fun a ↦ hB ⟨a.val.1, a.property⟩⟩
    exact Nat.card_eq_zero.mpr (Or.inl inferInstance)

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
