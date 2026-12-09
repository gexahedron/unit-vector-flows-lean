module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopFiniteBreak
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryClassTable
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryClassTable
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptivePureUnary
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumSelection
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl.FiniteCounts

/-! The actual finite top endpoints fill exactly the two-unary-piece break branch. -/

public noncomputable section

open Function TauCeti
open scoped Classical

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMorseBoundary FirstUnaryOperationSelection AdaptiveUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

/-- The only insertion block in this unary slot with two unary operations. -/
abbrev topUnaryBlock : AInfinityBlock 1 := ⟨1, 0⟩

theorem topWholeUnary_innerTuple :
    topUnaryBlock.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3] = ![3] := by
  have h : topUnaryBlock.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3] =
      topUnaryBlock.innerInputs ![3] :=
    topUnaryBlock.map_innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) (fun _ _ z ↦ z) ![3]
  refine h.trans ?_
  funext j
  change Fin 1 at j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
  rfl

private theorem top_outer (y : Fin 4) :
    topUnaryBlock.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3] y = ![y] := by
  have h : topUnaryBlock.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3] y =
      topUnaryBlock.replaceInputs ![3] y :=
    topUnaryBlock.map_replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) (fun _ _ z ↦ z) ![3] y
  refine h.trans ?_
  funext j
  change Fin 1 at j
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim _ _
  rfl

variable (D : Family)

local notation "C" => withMinimumCollisions D

private abbrev Inner (y : Fin 4) := (C).moduli topUnaryBlock.length
  (topUnaryBlock.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3]) y

private abbrev Outer (y : Fin 4) := (C).moduli topUnaryBlock.outerArity
  (topUnaryBlock.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3] y) 3

private theorem top_middle (y : Fin 4) (u : Inner D y) (v : Outer D y) : y = 2 := by
  let a := (unaryEquiv D ![3] y).symm (topWholeUnary_innerTuple ▸ u)
  let b := (unaryEquiv D ![y] 3).symm ((top_outer y) ▸ v)
  fin_cases y
  · exact ((not_supported_empty D (i := 0) (z := 3) (by decide) (by decide) (by decide)).false b).elim
  · exact ((not_supported_empty D (i := 3) (z := 1) (by decide) (by decide) (by decide)).false a).elim
  · rfl
  · exact ((not_supported_empty D (i := 3) (z := 3) (by decide) (by decide) (by decide)).false a).elim

private def inputTransport {α : Type} (A : α → Type) {x y : α} (h : x = y) : A x ≃ A y where
  toFun a := h ▸ a
  invFun a := h.symm ▸ a
  left_inv a := by cases h; rfl
  right_inv a := by cases h; rfl

private def innerEquiv : Inner D 2 ≃ Fin 3 :=
  (inputTransport (fun x ↦ (C).moduli 1 x 2) topWholeUnary_innerTuple).trans
    ((unaryEquiv D ![3] 2).symm.trans (topEquiv D))

private def outerEquiv : Outer D 2 ≃ TopMorseTail :=
  (inputTransport (fun x ↦ (C).moduli 1 x 3) (top_outer 2)).trans
    ((unaryEquiv D ![2] 3).symm.trans
      ((ascendingEquiv D 2 3 rfl).trans (pureUnaryEquivSlice 2 3 rfl)))

private theorem innerEquiv_class (a : Inner D 2) :
    (C).relClass 1 (topUnaryBlock.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3]) 2 a =
      trineDiagonalBasis (innerEquiv D a) := by
  have h := unaryEquiv_class D ![3] 2 ((unaryEquiv D ![3] 2).symm (topWholeUnary_innerTuple ▸ a))
  rw [Equiv.apply_symm_apply, relClass_transport] at h
  exact h.trans (topEquiv_class D _)

private theorem outerEquiv_class (a : Outer D 2) :
    (C).relClass 1 (topUnaryBlock.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3] (2 : Fin 4)) 3 a = 0 := by
  have h := unaryEquiv_class D ![2] 3 ((unaryEquiv D ![2] 3).symm ((top_outer 2) ▸ a))
  rw [Equiv.apply_symm_apply, relClass_transport] at h
  exact h.trans (ascending_class D 2 3 rfl _)

abbrev TopWholeUnaryBroken := {a : (C).Broken ![3] 3 // a.1 = topUnaryBlock}

private def packTopMorseBreak (a : Fin 3 × TopMorseTail) : TopWholeUnaryBroken D :=
  ⟨⟨topUnaryBlock, 2, (innerEquiv D).symm a.1, (outerEquiv D).symm a.2⟩, rfl⟩

/-- Exhaustive exact comparison for the top break with two unary pieces.
The first piece is the actual upper disc and the second is the complete
Morse trajectory quotient for the very same field. -/
def topWholeUnaryBrokenEquiv : Fin 3 × TopMorseTail ≃ TopWholeUnaryBroken D :=
  Equiv.ofBijective (packTopMorseBreak D) ⟨by
    rintro ⟨i, s⟩ ⟨j, t⟩ h
    have he := eq_of_heq (Sigma.ext_iff.mp (congrArg Subtype.val h)).2
    have hf := eq_of_heq (Sigma.ext_iff.mp he).2
    exact Prod.ext ((innerEquiv D).symm.injective (congrArg Prod.fst hf))
      ((outerEquiv D).symm.injective (congrArg Prod.snd hf)), by
    rintro ⟨⟨b, y, u, v⟩, hb⟩
    change b = topUnaryBlock at hb
    subst b
    have h := top_middle D y u v
    subst y
    exact ⟨⟨innerEquiv D u, outerEquiv D v⟩, by simp [packTopMorseBreak]⟩⟩

theorem topWholeUnaryBrokenEquiv_class (a : Fin 3 × TopMorseTail) :
    (C).brokenClass ![3] 3 (topWholeUnaryBrokenEquiv D a).val = trineDiagonalBasis a.1 := by
  change (C).relClass 1 (topUnaryBlock.innerTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3])
      2 ((innerEquiv D).symm a.1) +
    (C).relClass 1 (topUnaryBlock.replaceTuple (H := fun _ _ : Unit ↦ Fin 4) (fun _ ↦ ()) ![3] (2 : Fin 4))
      3 ((outerEquiv D).symm a.2) = _
  rw [innerEquiv_class, outerEquiv_class, Equiv.apply_symm_apply, add_zero]

theorem topWholeUnaryBrokenEquiv_inner (i : Fin 3) (a : TopMorseTail) :
    HEq (topWholeUnaryBrokenEquiv D (i, a)).val.2.2.1
      (topWholeUnary_innerTuple.symm ▸ unaryEquiv D ![3] 2 (.inr (topFiniteBead i))) := by
  apply heq_of_eq
  change (innerEquiv D).symm i = _
  apply (innerEquiv D).injective
  rw [Equiv.apply_symm_apply]
  apply trineDiagonalBasis.injective
  rw [← innerEquiv_class, relClass_transport, unaryEquiv_class]
  exact (topFiniteBead_class i).symm

/-- Each diagonal class has exactly the two actual Morse-break configurations. -/
theorem topWholeUnaryBroken_class_card (B : IntegralTrineRelativeSecondHomology) :
    Nat.card {a : TopWholeUnaryBroken D // (C).brokenClass ![3] 3 a.val = B} =
      if ∃ i : Fin 3, trineDiagonalBasis i = B then 2 else 0 := by
  let e := topWholeUnaryBrokenEquiv D
  have h (a : TopWholeUnaryBroken D) :
      (C).brokenClass ![3] 3 a.val = trineDiagonalBasis (e.symm a).1 := by
    have he := topWholeUnaryBrokenEquiv_class D (e.symm a)
    change (C).brokenClass ![3] 3 (e (e.symm a)).val = _ at he
    rwa [Equiv.apply_symm_apply] at he
  have hcount : Nat.card TopMorseTail = 2 :=
    (Nat.card_congr (pureUnaryEquivSlice 2 3 rfl).symm).trans (pureUnary_card 2 3 rfl)
  simpa only [hcount] using card_product_diagonal e.symm (fun a ↦ (C).brokenClass ![3] 3 a.val) h B

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
