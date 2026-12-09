module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighClasses
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptivePureUnary

/-! The counted stratum in the literal mixed unary operation selector. -/

public noncomputable section

open scoped Classical

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

open FirstUnaryOperationSelection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1650000

/-- The fixed top-to-minimum operation's stratum with two positive marked discs. -/
def hasTwoDiscs (D : Family) : (withAdaptivePureUnary D).moduli 1 ![3] 0 → Prop
  | .inl _ => False
  | .inr a => a.1 = 1

def selectedHighTwoDiscEquiv (D : Family) :
    HighTwoDisc ≃ {a : (withAdaptivePureUnary D).moduli 1 ![3] 0 // hasTwoDiscs D a} where
  toFun a := ⟨.inr ⟨1, a⟩, rfl⟩
  invFun
    | ⟨.inl _, h⟩ => h.elim
    | ⟨.inr ⟨n, a⟩, h⟩ => by
        have hn : n = 1 := h
        subst n
        exact a
  left_inv _ := rfl
  right_inv := by
    rintro ⟨a | ⟨n, a⟩, ha⟩
    · exact ha.elim
    · have hn : n = 1 := ha
      subst n
      rfl

theorem selectedHighTwoDiscEquiv_class (D : Family) (a : HighTwoDisc) :
    (withAdaptivePureUnary D).relClass 1 ![3] 0 (selectedHighTwoDiscEquiv D a).val = a.val.relClass := by
  simp [selectedHighTwoDiscEquiv, withAdaptivePureUnary]

theorem selectedHighTwoDisc_card (D : Family) :
    Nat.card {a : (withAdaptivePureUnary D).moduli 1 ![3] 0 // hasTwoDiscs D a} = 3 :=
  (Nat.card_congr (selectedHighTwoDiscEquiv D).symm).trans highTwoDisc_card

theorem selectedHighTwoDisc_class_card (D : Family) (B : IntegralTrineRelativeSecondHomology) :
    Nat.card {a : {a : (withAdaptivePureUnary D).moduli 1 ![3] 0 // hasTwoDiscs D a} //
      (withAdaptivePureUnary D).relClass 1 ![3] 0 a.val = B} =
      if trineDiagonalBasis 1 + trineDiagonalBasis 0 = B ∨
          trineDiagonalBasis 1 + trineDiagonalBasis 1 = B ∨
          trineDiagonalBasis 2 + trineDiagonalBasis 1 = B then 1 else 0 := by
  let e := (selectedHighTwoDiscEquiv D).subtypeEquiv
    (p := fun a ↦ a.val.relClass = B)
    (q := fun a ↦ (withAdaptivePureUnary D).relClass 1 ![3] 0 a.val = B)
    (fun a ↦ by rw [selectedHighTwoDiscEquiv_class])
  exact (Nat.card_congr e.symm).trans (highTwoDisc_class_card B)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary
