module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonY
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionBinarySelection
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumBoundary
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryClassTable
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonY
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionBinarySelection
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumSelection
import all JainFirst.PaperFaithful.Pearl.FiniteCounts

/-! The top and minimum cuts share the original literal minimum nullary data. -/

public noncomputable section

open Function TauCeti
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryMarkCollision FirstUnaryOperationSelection TriangleNullaryCarrier

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2350000

/-- The old minimum, nullary and unary fibres stay literal. The only
replaced slots are the two actual ordered top curvature Y slots. -/
@[expose] def withTopMinimumCommonCollisions (D : Family) : Family where
  moduli n x z :=
    {_a : TopCommonMinimumY // TopCollisionBinarySlot n x z} ⊕
      {_a : (withMinimumCollisions D).moduli n x z // ¬ TopCollisionBinarySlot n x z}
  relClass n x z := Sum.elim (fun _ ↦ 0) (fun a ↦ (withMinimumCollisions D).relClass n x z a.val)

def topMinimumCommonOtherEquiv (D : Family) (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4)
    (h : ¬ TopCollisionBinarySlot n x z) :
    (withMinimumCollisions D).moduli n x z ≃ (withTopMinimumCommonCollisions D).moduli n x z where
  toFun a := .inr ⟨a, h⟩
  invFun
    | .inl a => (h a.property).elim
    | .inr a => a.val
  left_inv _ := rfl
  right_inv
    | .inl a => (h a.property).elim
    | .inr _ => rfl

theorem topMinimumCommonOtherEquiv_class (D : Family) (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4)
    (h : ¬ TopCollisionBinarySlot n x z) (a : (withMinimumCollisions D).moduli n x z) :
    (withTopMinimumCommonCollisions D).relClass n x z (topMinimumCommonOtherEquiv D n x z h a) =
      (withMinimumCollisions D).relClass n x z a := by
  rfl

/-- Every previously counted unary class fibre enters the common selector literally. -/
theorem topMinimumCommon_unary_class_card (D : Family) (i z : Fin 4)
    (B : IntegralTrineRelativeSecondHomology) :
    Nat.card {a : (withTopMinimumCommonCollisions D).moduli 1 ![i] z //
      (withTopMinimumCommonCollisions D).relClass 1 ![i] z a = B} =
      actualUnaryClassTable i z B := by
  have h : ¬ TopCollisionBinarySlot 1 ![i] z := fun u ↦ (by decide : (1 : ℕ) ≠ 2) u.2.choose
  let e := (topMinimumCommonOtherEquiv D 1 ![i] z h).subtypeEquiv
    (p := fun a ↦ (withMinimumCollisions D).relClass 1 ![i] z a = B)
    (q := fun a ↦ (withTopMinimumCommonCollisions D).relClass 1 ![i] z a = B)
    (fun a ↦ by rw [topMinimumCommonOtherEquiv_class])
  exact (Nat.card_congr e.symm).trans (minimumSelection_unary_class_card_table D i z B)

abbrev topCommonBlock (upper : Bool) : AInfinityBlock 1 := ⟨0, topCommonNodeSlot upper⟩

private theorem topCommonBlock_eq (upper : Bool) : topCommonBlock upper = topCurvatureBlock (!upper) := rfl

/-- The normalized positive leaf is the very same actual minimum nullary
bead used by the independently verified minimum collision. -/
def topCommonCurvatureBroken (D : Family) (i : Fin 3) (upper : Bool) :
    (withTopMinimumCommonCollisions D).Broken ![3] 3 :=
  ⟨topCommonBlock upper, 0,
    .inr ⟨.inl ⟨⟨i, Quotient.mk _ (normalizedRaw i)⟩, rfl, rfl⟩, noBinaryAtZero _ _⟩,
    .inl ⟨topCommonMinimumY, by
      rw [topCommonBlock_eq]
      exact topCurvatureBlock_outerSlot (!upper)⟩⟩

theorem topCommonCurvatureBroken_class (D : Family) (i : Fin 3) (upper : Bool) :
    (withTopMinimumCommonCollisions D).brokenClass ![3] 3 (topCommonCurvatureBroken D i upper) =
      trineDiagonalBasis i := by
  change trineDiagonalBasis i + 0 = trineDiagonalBasis i
  exact add_zero _

private theorem noTopBinaryAtMinimum {n : ℕ} {x : Fin n → Fin 4} :
    ¬ TopCollisionBinarySlot n x 0 := by
  rintro ⟨h, _⟩
  exact (by decide : (0 : Fin 4) ≠ 3) h

private theorem noTopBinaryInUnaryBlock (b : AInfinityBlock 1) {x : Fin b.length → Fin 4} {z : Fin 4} :
    ¬ TopCollisionBinarySlot b.length x z := by
  rintro ⟨_, h, _, _⟩
  change b.1.val = 2 at h
  have hb : b.1.val < 2 := b.1.isLt
  omega

/-- Every broken component of the minimum unary slot is literally the
old physical component, including both nullary insertions. -/
def minimumBrokenEquivCommon (D : Family) :
    (withMinimumCollisions D).Broken ![0] 0 ≃ (withTopMinimumCommonCollisions D).Broken ![0] 0 :=
  Equiv.sigmaCongrRight fun b ↦ Equiv.sigmaCongrRight fun y ↦ Equiv.prodCongr
    (topMinimumCommonOtherEquiv D b.length
      (b.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0]) y (noTopBinaryInUnaryBlock b))
    (topMinimumCommonOtherEquiv D b.outerArity
      (b.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0] y) 0 noTopBinaryAtMinimum)

theorem minimumBrokenEquivCommon_class (D : Family) (u : (withMinimumCollisions D).Broken ![0] 0) :
    (withTopMinimumCommonCollisions D).brokenClass ![0] 0 (minimumBrokenEquivCommon D u) =
      (withMinimumCollisions D).brokenClass ![0] 0 u := by
  obtain ⟨b, y, u, v⟩ := u
  let x := b.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0]
  let z := b.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0] y
  change (withTopMinimumCommonCollisions D).relClass b.length x y
      (topMinimumCommonOtherEquiv D b.length x y (noTopBinaryInUnaryBlock b) u) +
    (withTopMinimumCommonCollisions D).relClass b.outerArity z 0
      (topMinimumCommonOtherEquiv D b.outerArity z 0 noTopBinaryAtMinimum v) = _
  rw [topMinimumCommonOtherEquiv_class, topMinimumCommonOtherEquiv_class]
  rfl

theorem minimumBoundaryRealizationCommon (D : Family) :
    PSS.BoundaryCompactification MinimumInterior minimumEndClass ∧
      PSS.ClassPreservingGluing minimumEndClass ((withTopMinimumCommonCollisions D).brokenClass ![0] 0) := by
  obtain ⟨hc, e, he⟩ := minimumBoundaryRealization D
  refine ⟨hc, e.trans (minimumBrokenEquivCommon D), fun a ↦ ?_⟩
  exact (he a).trans (minimumBrokenEquivCommon_class D (e a)).symm

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
