module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryCup
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumSelection
public import JainFirst.PaperFaithful.Pearl2.ClassicalProducts
import all JainFirst.PaperFaithful.Pearl.FiniteCounts
import all JainFirst.PaperFaithful.Pearl.Classical

/-! The entire zero-class binary witness belongs to one actual operation selector. -/

public noncomputable section

open Function
open scoped BigOperators

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryOperationSelection Pearl

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

/-- The rigid zero-disc binary branch, with the actual fixed ordered equations. -/
structure SharedRigidBinary (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4) where
  arity : n = 2
  index : (∑ j, (x j).val) = z.val
  configuration : SharedBinaryY (fun j ↦ x (Fin.cast arity.symm j)) z

@[expose] def sharedBinaryRemainder (D : Family) (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4)
    (u : (withMinimumCollisions D).moduli n x z) : Prop :=
  n ≠ 2 ∨ (0 < trineRelativeMaslov ((withMinimumCollisions D).relClass n x z u) ∧
    (z.val : ℤ) + trineRelativeMaslov ((withMinimumCollisions D).relClass n x z u) =
      ∑ j, ((x j).val : ℤ))

/-- The selected zero-class binary branch is exhaustive. Positive-class
binary data are supplied by the explicit complement in their actual index range. -/
@[expose] def withSharedRigidBinary (D : Family) : Family where
  moduli n x z := SharedRigidBinary n x z ⊕
    {u : (withMinimumCollisions D).moduli n x z // sharedBinaryRemainder D n x z u}
  relClass n x z := Sum.elim (fun _ ↦ 0) (fun u ↦ (withMinimumCollisions D).relClass n x z u.val)

/-- The same actual nullary and unary configurations are selected directly. -/
def sharedRigidBinary_otherArity (D : Family) (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4) (hn : n ≠ 2) :
    (withMinimumCollisions D).moduli n x z ≃ (withSharedRigidBinary D).moduli n x z where
  toFun u := .inr ⟨u, Or.inl hn⟩
  invFun
    | .inl u => (hn u.arity).elim
    | .inr u => u.val
  left_inv _ := rfl
  right_inv
    | .inl u => (hn u.arity).elim
    | .inr _ => rfl

theorem sharedRigidBinary_otherArity_class (D : Family) (n : ℕ) (x : Fin n → Fin 4) (z : Fin 4)
    (hn : n ≠ 2) (a : (withMinimumCollisions D).moduli n x z) :
    (withSharedRigidBinary D).relClass n x z (sharedRigidBinary_otherArity D n x z hn a) =
      (withMinimumCollisions D).relClass n x z a := by
  rfl

private theorem sharedBinaryRemainder_not_zero (D : Family) (x : Fin 2 → Fin 4) (z : Fin 4)
    (u : (withMinimumCollisions D).moduli 2 x z) (h : sharedBinaryRemainder D 2 x z u) :
    (withMinimumCollisions D).relClass 2 x z u ≠ 0 := by
  intro h0
  rcases h with hn | ⟨hp, _⟩
  · exact hn rfl
  · rw [h0, map_zero] at hp
    exact (lt_irrefl (0 : ℤ)) hp

private theorem tuple_index (i j z : Fin 4) (h : i.val + j.val = z.val) :
    (∑ k : Fin 2, ((![i, j] : Fin 2 → Fin 4) k).val) = z.val := by
  rw [Fin.sum_univ_two]
  exact h

def sharedRigidBinary_zeroClassEquiv (D : Family) (i j z : Fin 4) (h : i.val + j.val = z.val) :
    {u : (withSharedRigidBinary D).moduli 2 ![i, j] z //
        (withSharedRigidBinary D).relClass 2 ![i, j] z u = 0} ≃ SharedBinaryY ![i, j] z where
  toFun u := by
    rcases u with ⟨a | ⟨a, ha⟩, h0⟩
    · obtain ⟨he, hi, y⟩ := a
      have hr : he = rfl := Subsingleton.elim _ _
      cases hr
      exact y
    · exact (sharedBinaryRemainder_not_zero D _ _ a ha h0).elim
  invFun y := ⟨.inl ⟨rfl, tuple_index i j z h, y⟩, rfl⟩
  left_inv u := by
    rcases u with ⟨⟨he, hi, y⟩ | ⟨a, ha⟩, h0⟩
    · have hr : he = rfl := Subsingleton.elim _ _
      cases hr
      rfl
    · exact (sharedBinaryRemainder_not_zero D _ _ a ha h0).elim
  right_inv _ := rfl

/-- In a cup-degree slot the physical binary Y fills the entire rigid
branch, since a positive disc class has no remaining expected index. -/
theorem sharedRigidBinary_cupSlot_class_zero (D : Family) (x : Fin 2 → Fin 4) (z : Fin 4)
    (h : (∑ j, (x j).val) = z.val) (u : (withSharedRigidBinary D).moduli 2 x z) :
    (withSharedRigidBinary D).relClass 2 x z u = 0 := by
  rcases u with u | ⟨u, hu⟩
  · rfl
  · rcases hu with hn | ⟨hp, hd⟩
    · exact (hn rfl).elim
    · have hz : (∑ j : Fin 2, ((x j).val : ℤ)) = z.val := by exact_mod_cast h
      exact False.elim (by linarith only [hp, hd, hz])

def sharedRigidBinary_cupSlotEquiv (D : Family) (i j z : Fin 4) (h : i.val + j.val = z.val) :
    (withSharedRigidBinary D).moduli 2 ![i, j] z ≃ SharedBinaryY ![i, j] z :=
  (Equiv.subtypeUnivEquiv (fun u ↦ sharedRigidBinary_cupSlot_class_zero D ![i, j] z
    (tuple_index i j z h) u)).symm.trans (sharedRigidBinary_zeroClassEquiv D i j z h)

theorem sharedRigidBinary_zeroClass_card (D : Family) (i j z : Fin 4) (h : i.val + j.val = z.val) :
    Nat.card {u : (withSharedRigidBinary D).moduli 2 ![i, j] z //
        (withSharedRigidBinary D).relClass 2 ![i, j] z u = 0} = 1 :=
  (Nat.card_congr (sharedRigidBinary_zeroClassEquiv D i j z h)).trans (sharedBinaryCupY_card i j z h)

/-- The actual selected common binary datum supplies the exact
zero-class cup premise in the paper's trine comparison. -/
theorem sharedRigidBinary_trineCupAtZeroClass {k : Type} [Field k] [CharP k 2]
    (D : Family) (hf : (withSharedRigidBinary D).FiniteFibres) :
    TrineCupAtZeroClass (withSharedRigidBinary D) hf (trineCohomologyBasis (k := k)) := by
  intro i j z h
  rw [OperationFamily.counts_coefficient, sharedRigidBinary_zeroClass_card D i j z h,
    Nat.cast_one, map_one]
  exact (trineCohomologyBasis_cup i j z h).symm

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
