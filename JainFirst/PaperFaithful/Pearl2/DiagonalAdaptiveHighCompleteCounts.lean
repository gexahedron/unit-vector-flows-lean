module

public import JainFirst.PaperFaithful.Pearl2.MaslovFourHighMixedExclusion
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumSelection
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighAssembly
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnarySupport
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveHighAssembly

/-! Exhaustive counts for the full actual rigid top-to-minimum unary entry. -/

public noncomputable section

open scoped Classical

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

open FirstUnaryOperationSelection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem highUnary_every_twoDisc (D : Family) (a : (withAdaptivePureUnary D).moduli 1 ![3] 0) :
    hasTwoDiscs D a := by
  cases a with
  | inl a => exact ((by decide : (3 : ℕ) + 1 ≠ 0) a.property).elim
  | inr a =>
    obtain ⟨n, s, hs⟩ := a
    have hl := (rigidFibre_support (⟨n, s, hs⟩ : RigidFibre 3 0)).resolve_left
      (fun e ↦ (by decide : (3 : ℕ) ≠ 0 + 1) e.2.1)
    have hn : n ≤ 1 := hl.2.2.2
    interval_cases n
    · exact (highOneDisc_isEmpty.false ⟨s, hs⟩).elim
    · rfl

private def wholeHighToTwoDisc (D : Family) :
    (withAdaptivePureUnary D).moduli 1 ![3] 0 ≃
      {a : (withAdaptivePureUnary D).moduli 1 ![3] 0 // hasTwoDiscs D a} where
  toFun a := ⟨a, highUnary_every_twoDisc D a⟩
  invFun a := a.val
  left_inv _ := rfl
  right_inv _ := Subtype.ext rfl

/-- The entire high unary entry is the three counted two-disc configurations. -/
def completeHighUnaryEquiv (D : Family) : (withAdaptivePureUnary D).moduli 1 ![3] 0 ≃ HighTwoDisc :=
  (wholeHighToTwoDisc D).trans (selectedHighTwoDiscEquiv D).symm

theorem completeHighUnaryEquiv_class (D : Family) (a : (withAdaptivePureUnary D).moduli 1 ![3] 0) :
    (completeHighUnaryEquiv D a).val.relClass = (withAdaptivePureUnary D).relClass 1 ![3] 0 a := by
  have h := selectedHighTwoDiscEquiv_class D ((selectedHighTwoDiscEquiv D).symm (wholeHighToTwoDisc D a))
  rw [(selectedHighTwoDiscEquiv D).apply_symm_apply] at h
  exact h.symm

theorem completeHighUnary_card (D : Family) : Nat.card ((withAdaptivePureUnary D).moduli 1 ![3] 0) = 3 :=
  (Nat.card_congr (completeHighUnaryEquiv D)).trans highTwoDisc_card

theorem completeHighUnary_class_card (D : Family) (B : IntegralTrineRelativeSecondHomology) :
    Nat.card {a : (withAdaptivePureUnary D).moduli 1 ![3] 0 //
      (withAdaptivePureUnary D).relClass 1 ![3] 0 a = B} =
      if trineDiagonalBasis 1 + trineDiagonalBasis 0 = B ∨
          trineDiagonalBasis 1 + trineDiagonalBasis 1 = B ∨
          trineDiagonalBasis 2 + trineDiagonalBasis 1 = B then 1 else 0 := by
  let e := (completeHighUnaryEquiv D).subtypeEquiv
    (p := fun a ↦ (withAdaptivePureUnary D).relClass 1 ![3] 0 a = B)
    (q := fun a ↦ a.val.relClass = B)
    (fun a ↦ by rw [completeHighUnaryEquiv_class])
  exact (Nat.card_congr e).trans (highTwoDisc_class_card B)

theorem completeHighUnary_finite (D : Family) : Finite ((withAdaptivePureUnary D).moduli 1 ![3] 0) :=
  Nat.finite_of_card_ne_zero (by rw [completeHighUnary_card]; decide)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveUnary

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryOperationSelection AdaptiveUnary

theorem minimumSelection_completeHigh_card (D : Family) :
    Nat.card ((withMinimumCollisions D).moduli 1 ![3] 0) = 3 :=
  (Nat.card_congr (unaryEquiv D ![3] 0).symm).trans (completeHighUnary_card D)

theorem minimumSelection_completeHigh_class_card (D : Family) (B : IntegralTrineRelativeSecondHomology) :
    Nat.card {a : (withMinimumCollisions D).moduli 1 ![3] 0 //
      (withMinimumCollisions D).relClass 1 ![3] 0 a = B} =
      if trineDiagonalBasis 1 + trineDiagonalBasis 0 = B ∨
          trineDiagonalBasis 1 + trineDiagonalBasis 1 = B ∨
          trineDiagonalBasis 2 + trineDiagonalBasis 1 = B then 1 else 0 := by
  let e := (unaryEquiv D ![3] 0).subtypeEquiv
    (p := fun a ↦ (withAdaptivePureUnary D).relClass 1 ![3] 0 a = B)
    (q := fun a ↦ (withMinimumCollisions D).relClass 1 ![3] 0 a = B)
    (fun a ↦ by rw [unaryEquiv_class])
  exact (Nat.card_congr e.symm).trans (completeHighUnary_class_card D B)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
