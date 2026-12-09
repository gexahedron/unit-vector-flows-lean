module

public import JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryOperationSelection
import all JainFirst.CurvedAInfinity
import all JainFirst.PaperFaithful.Pearl.FiniteCounts
import all JainFirst.PaperFaithful.Pearl2.TriangleNullaryCarrier

/-!
# Installing the actual nullary collision pieces

The nullary geometry is selected as the whole marked disc plus output ray fibre.
The pure minimum binary slot uses the same field as the approaching unary family.
The remaining slots retain the existing local selection and its explicit complement.
-/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision

open FirstUnaryOperationSelection MorseCarriers TriangleNullaryCarrier
open Pearl

set_option backward.isDefEq.respectTransparency false

/-- The pure binary operation with three minimum ends. -/
@[expose] def MinimumBinarySlot (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4) : Prop :=
  n = 2 ∧ z = 0 ∧ ∀ j, x j = 0

/-- Select the actual nullary fibre and the same-field minimum Y-configuration.
Other slots are the previous local selection. -/
@[expose] def withCollisionEntries (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc) :
    Family where
  moduli n x z := {_a : TriangleNullaryCarrier.Fibre // n = 0 ∧ z = 0} ⊕
    ({_a : MinimumY // MinimumBinarySlot n x z} ⊕
      {_a : (withLocalEntries D discs).moduli n x z // n ≠ 0 ∧ ¬ MinimumBinarySlot n x z})
  relClass n x z := Sum.elim (fun a ↦ trineDiagonalBasis a.val.1)
    (Sum.elim (fun _ ↦ 0) (fun a ↦ (withLocalEntries D discs).relClass n x z a.val))

/-- The exact nullary slot is the whole actual marked disc and ray quotient. -/
def selectedNullaryEquiv (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc) :
    (withCollisionEntries D discs).moduli 0 ![] 0 ≃ TriangleNullaryCarrier.Fibre where
  toFun
    | .inl a => a.val
    | .inr (.inl y) => ((by decide : (0 : ℕ) ≠ 2) y.property.1).elim
    | .inr (.inr a) => (a.property.1 rfl).elim
  invFun a := .inl ⟨a, rfl, rfl⟩
  left_inv
    | .inl a => rfl
    | .inr (.inl y) => ((by decide : (0 : ℕ) ≠ 2) y.property.1).elim
    | .inr (.inr a) => (a.property.1 rfl).elim
  right_inv _ := rfl

theorem selectedNullaryEquiv_relClass (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (a : (withCollisionEntries D discs).moduli 0 ![] 0) :
    (withCollisionEntries D discs).relClass 0 ![] 0 a =
      trineDiagonalBasis (selectedNullaryEquiv D discs a).1 := by
  rcases a with a | (y | a)
  · rfl
  · exact ((by decide : (0 : ℕ) ≠ 2) y.property.1).elim
  · exact (a.property.1 rfl).elim

theorem selectedNullaryOther_isEmpty (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (z : Fin 4) (hz : z ≠ 0) : IsEmpty ((withCollisionEntries D discs).moduli 0 ![] z) := by
  constructor
  rintro (a | y | a)
  · exact hz a.property.2
  · exact (by decide : (0 : ℕ) ≠ 2) y.property.1
  · exact a.property.1 rfl

/-- The selected family satisfies the existing exhaustive nullary evaluation comparison. -/
theorem selectedNullary_realization (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc) :
    TriangleNullaryRealization (withCollisionEntries D discs) Incidence.axialBasePoint := by
  let e := (selectedNullaryEquiv D discs).trans fibreEquivIndex
  apply triangleNullaryRealization_of_enumeration _ _ (selectedNullaryOther_isEmpty D discs) e
  intro a
  rw [selectedNullaryEquiv_relClass]
  unfold e fibreEquivIndex
  rfl

private abbrev block (upper : Bool) : AInfinityBlock 1 := ⟨0, nodeSlot upper⟩

private theorem block_outer_zero (upper : Bool) (j : Fin (block upper).outerArity) :
    (block upper).replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0] 0 j = 0 := by
  have h := (block upper).map_replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ())
    (fun _ _ z ↦ z) ![0] (0 : Fin 4)
  change (block upper).replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![0] 0 =
    (block upper).replaceInputs ![0] 0 at h
  rw [h]
  have hzero (j : Fin 1) : (![0] : Fin 1 → Fin 4) j = 0 := by
    rw [Subsingleton.elim j (0 : Fin 1)]
    rfl
  unfold AInfinityBlock.replaceInputs
  split
  · exact hzero _
  · split
    · rfl
    · exact hzero _

private theorem block_outer_arity (upper : Bool) : (block upper).outerArity = 2 := by
  cases upper <;> rfl

/-- Glue the actual normalized nullary disc to the exact ordered input of the
same-field minimum Y-configuration as an insertion of the selected family. -/
def toCollisionBroken (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (i : Fin 3) (upper : Bool) : (withCollisionEntries D discs).Broken ![0] 0 :=
  ⟨block upper, 0, .inl ⟨⟨i, Quotient.mk _ (normalizedRaw i)⟩, rfl, rfl⟩,
    .inr (.inl ⟨MinimumY.minimum, block_outer_arity upper, rfl, block_outer_zero upper⟩)⟩

theorem toCollisionBroken_class (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (i : Fin 3) (upper : Bool) :
    (withCollisionEntries D discs).brokenClass ![0] 0 (toCollisionBroken D discs i upper) =
      trineDiagonalBasis i := add_zero _

theorem toCollisionBroken_matches_target_class
    (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc) (i : Fin 3) (upper : Bool) :
    (withCollisionEntries D discs).brokenClass ![0] 0 (toCollisionBroken D discs i upper) =
      (target i upper).tree.relClass :=
  (toCollisionBroken_class D discs i upper).trans (target_relClass i upper).symm

theorem toCollisionBroken_injective (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc)
    (i : Fin 3) : Injective (toCollisionBroken D discs i) := by
  intro s t h
  have he := congrArg (fun q : (withCollisionEntries D discs).Broken ![0] (0 : Fin 4) ↦ q.1.start) h
  change (nodeSlot s).val = (nodeSlot t).val at he
  cases s <;> cases t <;> simp_all [nodeSlot]

theorem selected_collision_count
    (D : Family) (discs : ∀ n x z, D.moduli n x z → List TrineDisc) (i : Fin 3) :
    Nat.card (Set.range (toCollisionBroken D discs i)) = 2 :=
  (Nat.card_congr (Equiv.ofInjective _ (toCollisionBroken_injective D discs i)).symm).trans (by simp)

end JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
