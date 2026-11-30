module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonBroken
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionEndMap
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonBroken
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopMinimumCommonSelection
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionWholeBroken
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionBinarySelection
import all JainFirst.PaperFaithful.Pearl.FiniteCounts

/-! The finite cut preserves both literal original unary pieces. -/

public noncomputable section

open TauCeti

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryOperationSelection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

private theorem notBinaryAtUnary (x : Fin 1 → Fin 4) (z : Fin 4) : ¬ TopCollisionBinarySlot 1 x z :=
  fun h ↦ (by decide : (1 : ℕ) ≠ 2) h.2.choose

private theorem sameUnary_inverse_preserved (D : Family) (x : Fin 1 → Fin 4) (z : Fin 4)
    (a : (withMinimumCollisions D).moduli 1 x z) :
    (previousTopSlot D 1 x z).symm ((sameUnary D x z).symm a) =
      topMinimumCommonOtherEquiv D 1 x z (notBinaryAtUnary x z) a := by
  change (Sum.inr ⟨withTopCollisionNullaryEquiv D 1 x z ((withTopCollisionNullaryEquiv D 1 x z).symm a),
    notBinaryAtUnary x z⟩ : (withTopMinimumCommonCollisions D).moduli 1 x z) = .inr ⟨a, notBinaryAtUnary x z⟩
  rw [Equiv.apply_symm_apply]

/-- Keep the actual upper bead and the actual complete Morse tail unchanged inside the common selector. -/
def topCommonMorseBroken (D : Family) (a : TopWholeUnaryBroken D) :
    (withTopMinimumCommonCollisions D).Broken ![3] 3 := by
  obtain ⟨⟨b, y, u, v⟩, hb⟩ := a
  change b = topUnaryBlock at hb
  subst b
  exact ⟨topUnaryBlock, y, .inr ⟨u, notBinaryAtUnary _ _⟩, .inr ⟨v, notBinaryAtUnary _ _⟩⟩

private theorem earlierMorse_eq_common (D : Family) (a : TopWholeUnaryBroken D) :
    (previousTopBroken D).symm ((topUnaryBrokenComparison D).symm a).val = topCommonMorseBroken D a := by
  obtain ⟨⟨b, y, u, v⟩, hb⟩ := a
  change b = topUnaryBlock at hb
  subst b
  let x := topUnaryBlock.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3]
  let z := topUnaryBlock.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3] y
  change (⟨topUnaryBlock, y, (previousTopSlot D 1 x y).symm ((sameUnary D x y).symm u),
    (previousTopSlot D 1 z 3).symm ((sameUnary D z 3).symm v)⟩ : (withTopMinimumCommonCollisions D).Broken ![3] 3) =
    ⟨topUnaryBlock, y, topMinimumCommonOtherEquiv D 1 x y (notBinaryAtUnary x y) u,
      topMinimumCommonOtherEquiv D 1 z 3 (notBinaryAtUnary z 3) v⟩
  rw [sameUnary_inverse_preserved, sameUnary_inverse_preserved]

theorem topCommonEndEquivBroken_finite (D : Family) (i : Fin 3) (a : TopFiniteEnd D i) :
    topCommonEndEquivBroken D ⟨i, .inl a⟩ = topCommonMorseBroken D a.val := by
  change (previousTopBroken D).symm (topSelectedPhysicalEndEquivBroken D ⟨i, .inl a⟩) = _
  rw [topSelectedPhysicalEndEquivBroken_finite]
  exact earlierMorse_eq_common D a.val

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
