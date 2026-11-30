module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumSelection
public import JainFirst.PaperFaithful.Pearl2.MaslovFourRepeatedClassCounts

/-! The high repeated-class counts in the selection with the minimum collision pieces. -/

public noncomputable section

open scoped Classical

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryOperationSelection AdaptiveUnary

set_option backward.isDefEq.respectTransparency false

private def highRepeatedClassEquiv (D : Family) (i : Fin 3) :
    {a : (withAdaptivePureUnary D).moduli 1 ![3] 0 //
      (withAdaptivePureUnary D).relClass 1 ![3] 0 a = trineDiagonalBasis i + trineDiagonalBasis i} ≃
    {a : (withMinimumCollisions D).moduli 1 ![3] 0 //
      (withMinimumCollisions D).relClass 1 ![3] 0 a = trineDiagonalBasis i + trineDiagonalBasis i} :=
  (unaryEquiv D ![3] 0).subtypeEquiv (fun a ↦ by rw [unaryEquiv_class])

/-- These counts use the identical selected family that realizes the full
minimum unary boundary and its physical collision pieces. -/
theorem minimumSelection_highRepeated_class_card (D : Family) (i : Fin 3) :
    Nat.card {a : (withMinimumCollisions D).moduli 1 ![3] 0 //
      (withMinimumCollisions D).relClass 1 ![3] 0 a = trineDiagonalBasis i + trineDiagonalBasis i} =
      if i = 1 then 1 else 0 :=
  (Nat.card_congr (highRepeatedClassEquiv D i).symm).trans (highUnary_repeated_class_card D i)

theorem minimumSelection_highRepeated_class_finite (D : Family) (i : Fin 3) :
    Finite {a : (withMinimumCollisions D).moduli 1 ![3] 0 //
      (withMinimumCollisions D).relClass 1 ![3] 0 a = trineDiagonalBasis i + trineDiagonalBasis i} := by
  let := highUnary_repeated_class_finite D i
  exact Finite.of_equiv _ (highRepeatedClassEquiv D i)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
