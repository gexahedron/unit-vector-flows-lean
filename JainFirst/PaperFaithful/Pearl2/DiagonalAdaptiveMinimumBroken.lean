module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumSelection
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumSectors
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumSelection
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveUnaryFamily
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumRays
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMorseBoundary
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryCollisionSelection
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryBrokenExhaustion
import all JainFirst.PaperFaithful.Pearl2.TopUnaryCarrier

/-! The actual endpoint pieces in the full selected minimum broken fibre. -/

public noncomputable section

open Function Set TauCeti
open JainFirst.Floer
open scoped Classical

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMarkCollision FirstUnaryMorseBoundary FirstUnaryOperationSelection
open FirstUnaryStrings MorseCarriers AdaptiveUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

abbrev NewAntipodalTrajectory := trineAdaptiveField_adapted.morseTrajectorySlice
  (trineShearMorsePoint 1) (trineShearMorsePoint 0)

private def antipodalOrbit (i : Fin 3) : MarkedOrbit :=
  ⟨⟨trineDiagonalBasis i, Quotient.mk _ (antipodal i).disc⟩, TopUnary.diagonal_ne_zero i⟩

private def antipodalString (i : Fin 3) : AdaptiveUnary.String 1 0 0 where
  disc _ := antipodalOrbit i
  duration := Fin.elim0
  attachment j := j.elim0
  output := (antipodal i).output
  input := (antipodal i).input

private theorem antipodalString_class (i : Fin 3) : (antipodalString i).relClass = trineDiagonalBasis i := by
  rw [AdaptiveUnary.String.relClass, Fin.sum_univ_one]
  rfl

variable (D : Family)

local notation "U" => withAdaptivePureUnary D
local notation "C" => withMinimumCollisions D

private def antipodalPiece (i : Fin 3) : (U).moduli 1 ![1] 0 :=
  .inr ⟨0, antipodalString i, by
    rw [AdaptiveUnary.String.expectedDimension_eq, antipodalString_class, trineRelativeMaslov_diagonalBasis]
    norm_num⟩

private theorem antipodalPiece_class (i : Fin 3) : (U).relClass 1 ![1] 0 (antipodalPiece D i) = trineDiagonalBasis i :=
  antipodalString_class i

private theorem antipodalPiece_eq_inv (i : Fin 3) : antipodalPiece D i = (adaptiveFirstIndex D).symm i := by
  apply (adaptiveFirstIndex D).injective
  rw [Equiv.apply_symm_apply]
  apply trineDiagonalBasis.injective
  exact (adaptiveFirstIndex_class D _).symm.trans (antipodalPiece_class D i)

private def purePieceEquiv : (U).moduli 1 ![0] 1 ≃ NewAntipodalTrajectory :=
  (minimumPureEquiv D).trans (pureUnaryEquivSlice 0 1 rfl)

private theorem purePiece_class (s : NewAntipodalTrajectory) :
    (U).relClass 1 ![0] 1 ((purePieceEquiv D).symm s) = 0 := by
  simp [purePieceEquiv, minimumPureEquiv, withAdaptivePureUnary]

/-- The physical Morse-break pieces use the new exact half-rays and the
new complete trajectory quotient. -/
def toAdaptiveMorseBroken (i : Fin 3) (s : NewAntipodalTrajectory) : (C).Broken ![0] 0 :=
  ⟨wholeUnary, 1,
    unaryEquiv D _ _ (wholeUnary_inner.symm ▸ (purePieceEquiv D).symm s),
    unaryEquiv D _ _ (wholeUnary_outer.symm ▸ antipodalPiece D i)⟩

theorem toAdaptiveMorseBroken_class (i : Fin 3) (s : NewAntipodalTrajectory) :
    (C).brokenClass ![0] 0 (toAdaptiveMorseBroken D i s) = trineDiagonalBasis i := by
  change (C).relClass 1 _ 1 (unaryEquiv D _ _ (wholeUnary_inner.symm ▸ (purePieceEquiv D).symm s)) +
    (C).relClass 1 _ 0 (unaryEquiv D _ _ (wholeUnary_outer.symm ▸ antipodalPiece D i)) = _
  rw [unaryEquiv_class, unaryEquiv_class]
  rw [relClass_transport, relClass_transport]
  rw [purePiece_class, antipodalPiece_class, zero_add]

/-- The collision uses the unchanged stable ghost and the actual one-marked
disc at the stationary minimum. -/
def toAdaptiveCollisionBroken (i : Fin 3) (upper : Bool) : (C).Broken ![0] 0 :=
  ⟨block upper, 0, .inl ⟨⟨i, Quotient.mk _ (TriangleNullaryCarrier.normalizedRaw i)⟩, rfl, rfl⟩,
    .inr (.inl ⟨MinimumY.minimum, block_outer_arity upper, rfl, block_outer_zero upper⟩)⟩

theorem toAdaptiveCollisionBroken_class (i : Fin 3) (upper : Bool) :
    (C).brokenClass ![0] 0 (toAdaptiveCollisionBroken D i upper) = trineDiagonalBasis i :=
  add_zero _

/-- The two types of physical endpoints with their literal operation data. -/
def toAdaptiveLocalBroken (i : Fin 3) : NewAntipodalTrajectory ⊕ Bool → (C).Broken ![0] 0 :=
  Sum.elim (toAdaptiveMorseBroken D i) (toAdaptiveCollisionBroken D i)

theorem toAdaptiveLocalBroken_class (i : Fin 3) (a : NewAntipodalTrajectory ⊕ Bool) :
    (C).brokenClass ![0] 0 (toAdaptiveLocalBroken D i a) = trineDiagonalBasis i := by
  cases a with
  | inl s => exact toAdaptiveMorseBroken_class D i s
  | inr b => exact toAdaptiveCollisionBroken_class D i b

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
