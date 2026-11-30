module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptivePureUnary
public import JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionSelection
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptivePureUnary
import all JainFirst.PaperFaithful.Pearl2.RegMorseIncidence

/-! Physical nullary, unary and minimum-Y branches for the new unary datum. -/

public noncomputable section

open Function TauCeti

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMarkCollision FirstUnaryOperationSelection AdaptiveUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- The fixed minimum collision pieces are inserted into the physical adapted
unary selection. The supplied complement remains explicit. -/
@[expose] def withMinimumCollisions (D : Family) : Family where
  moduli n x z := {_a : TriangleNullaryCarrier.Fibre // n = 0 ∧ z = 0} ⊕
    ({_a : MinimumY // MinimumBinarySlot n x z} ⊕
      {_a : (withAdaptivePureUnary D).moduli n x z // n ≠ 0 ∧ ¬ MinimumBinarySlot n x z})
  relClass n x z := Sum.elim (fun a ↦ trineDiagonalBasis a.val.1)
    (Sum.elim (fun _ ↦ 0) (fun a ↦ (withAdaptivePureUnary D).relClass n x z a.val))

/-- At unary arity the physical mixed carrier is used directly. -/
def unaryEquiv (D : Family) (x : Fin 1 → Fin 4) (z : Fin 4) :
    (withAdaptivePureUnary D).moduli 1 x z ≃ (withMinimumCollisions D).moduli 1 x z where
  toFun a := .inr (.inr ⟨a, one_ne_zero, fun h ↦ (by decide : (1 : ℕ) ≠ 2) h.1⟩)
  invFun
    | .inl a => (one_ne_zero a.property.1).elim
    | .inr (.inl a) => ((by decide : (1 : ℕ) ≠ 2) a.property.1).elim
    | .inr (.inr a) => a.val
  left_inv _ := rfl
  right_inv
    | .inl a => (one_ne_zero a.property.1).elim
    | .inr (.inl a) => ((by decide : (1 : ℕ) ≠ 2) a.property.1).elim
    | .inr (.inr _) => rfl

theorem unaryEquiv_class (D : Family) (x : Fin 1 → Fin 4) (z : Fin 4)
    (a : (withAdaptivePureUnary D).moduli 1 x z) :
    (withMinimumCollisions D).relClass 1 x z (unaryEquiv D x z a) = (withAdaptivePureUnary D).relClass 1 x z a := by
  simp [withMinimumCollisions, unaryEquiv]

theorem unaryInputMinimum_output (D : Family) (z : Fin 4)
    (a : (withAdaptivePureUnary D).moduli 1 ![0] z) : z = 1 := by
  cases a with
  | inl a =>
    apply Fin.ext
    exact a.property.symm
  | inr a =>
    have he := unary_rigidIndex D ![0] z a
    have h := he.2
    change (z.val : ℤ) + trineRelativeMaslov a.2.val.relClass = 0 + 1 at h
    have hp : 2 ≤ trineRelativeMaslov a.2.val.relClass := he.1
    have hz : 0 ≤ (z.val : ℤ) := Int.natCast_nonneg _
    have hf : False := by linarith only [h, hp, hz]
    exact hf.elim

def minimumPureEquiv (D : Family) : (withAdaptivePureUnary D).moduli 1 ![0] 1 ≃ PureUnary 0 1 where
  toFun
    | .inl a => a.val
    | .inr a => by
        have he := unary_rigidIndex D ![0] 1 a
        have h : (1 : ℤ) + trineRelativeMaslov a.2.val.relClass = 0 + 1 := he.2
        have hp : 2 ≤ trineRelativeMaslov a.2.val.relClass := he.1
        exact False.elim (by linarith only [h, hp])
  invFun a := .inl ⟨a, rfl⟩
  left_inv
    | .inl a => rfl
    | .inr a => by
        have he := unary_rigidIndex D ![0] 1 a
        have h : (1 : ℤ) + trineRelativeMaslov a.2.val.relClass = 0 + 1 := he.2
        have hp : 2 ≤ trineRelativeMaslov a.2.val.relClass := he.1
        exact False.elim (by linarith only [h, hp])
  right_inv _ := rfl

def adaptiveFirstIndex (D : Family) : (withAdaptivePureUnary D).moduli 1 ![1] 0 ≃ Fin 3 := by
  let (i : Fin 3) := Incidence.twoMarkedIncidenceFibreUnique i
  exact ((positiveDescendingEquiv D 1 0 (by decide)).trans (firstEntryEquiv D)).trans
    ⟨Sigma.fst, fun i ↦ ⟨i, default⟩,
      fun a ↦ Sigma.ext rfl (heq_of_eq (Subsingleton.elim _ _)), fun _ ↦ rfl⟩

theorem adaptiveFirstIndex_class (D : Family) (a : (withAdaptivePureUnary D).moduli 1 ![1] 0) :
    (withAdaptivePureUnary D).relClass 1 ![1] 0 a = trineDiagonalBasis (adaptiveFirstIndex D a) :=
  (positiveDescendingEquiv_class D 1 0 (by decide) a).symm.trans
    (firstEntryEquiv_class D (positiveDescendingEquiv D 1 0 (by decide) a))

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
