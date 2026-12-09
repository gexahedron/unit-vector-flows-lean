module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopMinimumCommonSelection
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionBoundaryInterface
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopMinimumCommonSelection
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonY
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionWholeBroken
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionBinarySelection
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionSelection
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopLocalCompact
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionConvergence
import all JainFirst.PaperFaithful.Pearl.FiniteCounts

/-! The complete ordered top broken carrier on the common minimum data. -/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryMarkCollision FirstUnaryOperationSelection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private def actualTopYEquiv : TopCommonMinimumY ≃ TopCollisionBinaryY where
  toFun _ := topCollisionBinaryY
  invFun _ := topCommonMinimumY
  left_inv a := (topCommonMinimumY_unique a).symm
  right_inv a := (topCollisionBinaryY_unique a).symm

private def previousTopSlot (D : Family) (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4) :
    (withTopMinimumCommonCollisions D).moduli n x z ≃ (withTopCollisionPieces D).moduli n x z :=
  Equiv.sumCongr (actualTopYEquiv.subtypeEquiv (fun _ ↦ Iff.rfl))
    ((withTopCollisionNullaryEquiv D n x z).symm.subtypeEquiv (fun _ ↦ Iff.rfl))

private theorem previousTopSlot_class (D : Family) (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4)
    (a : (withTopMinimumCommonCollisions D).moduli n x z) :
    (withTopCollisionPieces D).relClass n x z (previousTopSlot D n x z a) =
      (withTopMinimumCommonCollisions D).relClass n x z a := by
  rcases a with a | ⟨a, ha⟩
  · rfl
  · have h := withTopCollisionNullaryEquiv_class D n x z ((withTopCollisionNullaryEquiv D n x z).symm a)
    rw [Equiv.apply_symm_apply] at h
    exact h.symm

private def previousTopBroken (D : Family) :
    (withTopMinimumCommonCollisions D).Broken ![3] 3 ≃ (withTopCollisionPieces D).Broken ![3] 3 :=
  Equiv.sigmaCongrRight fun b ↦ Equiv.sigmaCongrRight fun y ↦ Equiv.prodCongr
    (previousTopSlot D b.length (b.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3]) y)
    (previousTopSlot D b.outerArity (b.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3] y) 3)

private theorem previousTopBroken_class (D : Family) (a : (withTopMinimumCommonCollisions D).Broken ![3] 3) :
    (withTopCollisionPieces D).brokenClass ![3] 3 (previousTopBroken D a) =
      (withTopMinimumCommonCollisions D).brokenClass ![3] 3 a := by
  obtain ⟨b, y, u, v⟩ := a
  let x := b.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3]
  let z := b.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3] y
  change (withTopCollisionPieces D).relClass b.length x y (previousTopSlot D b.length x y u) +
      (withTopCollisionPieces D).relClass b.outerArity z 3 (previousTopSlot D b.outerArity z 3 v) =
    (withTopMinimumCommonCollisions D).relClass b.length x y u +
      (withTopMinimumCommonCollisions D).relClass b.outerArity z 3 v
  rw [previousTopSlot_class, previousTopSlot_class]

private theorem commonCurvature_prev (D : Family) (i : Fin 3) (upper : Bool) :
    (previousTopBroken D).symm (topCurvatureBroken D i (!upper)) = topCommonCurvatureBroken D i upper := by
  let : Subsingleton (TriangleNullaryCarrier.ClassFibre (trineDiagonalBasis i)) :=
    ((Nat.card_eq_one_iff_unique).1 (by
      rw [← topCollisionNullaryClass_card_eq_selected, topCollisionNullaryClass_diagonal_card])).1
  have h : topCollisionNullaryClassEquivSelected (trineDiagonalBasis i)
      (Quotient.mk _ (topCollisionNullaryNormalized i)) =
        Quotient.mk _ (TriangleNullaryCarrier.normalizedRaw i) := Subsingleton.elim _ _
  let insert (q : TriangleNullaryCarrier.ClassFibre (trineDiagonalBasis i)) :
      (withTopMinimumCommonCollisions D).Broken ![3] 3 :=
    ⟨topCommonBlock upper, 0,
      .inr ⟨.inl ⟨⟨i, q⟩, rfl, rfl⟩, noBinaryAtZero _ _⟩,
      .inl ⟨topCommonMinimumY, topCurvatureBlock_outerSlot (!upper)⟩⟩
  exact congrArg insert h

private theorem minimumTarget_injective (i : Fin 3) : Injective (target i) := by
  intro a b h
  have hp := congrArg (fun q : TwoMarkedStableDisc ↦ q.secondMark.val) h
  rw [second_mark_val, second_mark_val] at hp
  have he := congrArg Complex.im (OnePoint.coe_injective hp)
  cases a <;> cases b <;> first | rfl | norm_num [ghostInputPosition] at he

private def targetTag (i : Fin 3) : Bool ≃ range (target i) :=
  Equiv.ofInjective (target i) (minimumTarget_injective i)

abbrev TopCommonPhysicalEnd (D : Family) (i : Fin 3) := TopFiniteEnd D i ⊕ range (target i)
abbrev TopCommonPhysicalEnds (D : Family) := Σ i : Fin 3, TopCommonPhysicalEnd D i

def topCommonEndClass (D : Family) (u : TopCommonPhysicalEnds D) :
    IntegralTrineRelativeSecondHomology := trineDiagonalBasis u.1

private def reverseTag : Bool ≃ Bool := ⟨(!·), (!·), Bool.not_not, Bool.not_not⟩

private def topCommonEndTags (D : Family) :
    TopCommonPhysicalEnds D ≃ (Fin 3 × TopMorseTail) ⊕ (Fin 3 × Bool) :=
  (Equiv.sigmaSumDistrib (TopFiniteEnd D) (fun i ↦ range (target i))).trans
    (Equiv.sumCongr
      (Equiv.sigmaEquivProdOfEquiv (fun i ↦ (finiteEndEquiv D i).symm))
      (Equiv.sigmaEquivProdOfEquiv (fun i ↦ (targetTag i).symm.trans reverseTag)))

/-- Every end is sent to a genuine broken element of the common family.
The curvature order starts at the actual top output, so its two signs are reversed. -/
def topCommonEndEquivBroken (D : Family) :
    TopCommonPhysicalEnds D ≃ (withTopMinimumCommonCollisions D).Broken ![3] 3 :=
  (topCommonEndTags D).trans ((topActualWholeBrokenEquiv D).trans (previousTopBroken D).symm)

theorem topCommonEndEquivBroken_class (D : Family) (a : TopCommonPhysicalEnds D) :
    (withTopMinimumCommonCollisions D).brokenClass ![3] 3 (topCommonEndEquivBroken D a) =
      topCommonEndClass D a := by
  let b := topCommonEndTags D a
  let v := topActualWholeBrokenEquiv D b
  change (withTopMinimumCommonCollisions D).brokenClass ![3] 3 ((previousTopBroken D).symm v) = _
  rw [← previousTopBroken_class, Equiv.apply_symm_apply, topActualWholeBrokenEquiv_class]
  obtain ⟨i, a | a⟩ := a <;> rfl

theorem topCommonEndEquivBroken_collision (D : Family) (i : Fin 3) (upper : Bool) :
    topCommonEndEquivBroken D ⟨i, .inr ⟨target i upper, mem_range_self upper⟩⟩ =
      topCommonCurvatureBroken D i upper := by
  have ht : (targetTag i).symm ⟨target i upper, mem_range_self upper⟩ = upper :=
    (targetTag i).symm_apply_apply upper
  change (previousTopBroken D).symm
    (topActualWholeBrokenEquiv D (.inr (i, !((targetTag i).symm ⟨target i upper, mem_range_self upper⟩)))) = _
  rw [ht]
  exact commonCurvature_prev D i upper

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
