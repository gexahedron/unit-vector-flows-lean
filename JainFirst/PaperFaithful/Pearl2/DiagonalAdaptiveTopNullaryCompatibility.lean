module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopNativeCollision
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveNullaryClassTable
import all JainFirst.PaperFaithful.Pearl2.MorseCarriers
import all JainFirst.PaperFaithful.Pearl2.TriangleNullaryCarrier

/-! The actual fixed-data attachment required to compare the top collision to a nullary insertion. -/

public noncomputable section

open TauCeti
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryOperationSelection MorseCarriers

set_option backward.isDefEq.respectTransparency false

local notation "p₃" => trineShearMorsePoint (3 : Fin 4)
local notation "p₀" => trineShearMorsePoint (0 : Fin 4)
local notation "Φ" => trineAdaptiveField_adapted.flow

/-- Read the actual ordered mark of the selected nullary disc quotient. -/
def selectedNullaryMarkedEval (D : Family) (u : (withMinimumCollisions D).moduli 0 ![] 0) : TrineLevel :=
  let a := selectedMinimumNullaryEquiv D u
  DiscModuli.eval 0 (TriangleNullaryCarrier.classToDisc (trineDiagonalBasis a.1) a.2).val

theorem selectedNullaryMarkedEval_eq_minimum (D : Family) (u : (withMinimumCollisions D).moduli 0 ![] 0) :
    selectedNullaryMarkedEval D u = p₀ := by
  let a := selectedMinimumNullaryEquiv D u
  exact (TriangleNullaryCarrier.classToDisc (trineDiagonalBasis a.1) a.2).property.trans
    trineShearMorsePoint_zero.symm

/-- The geometric identification of this stable collision with a curvature
insertion cannot use any actual nullary solution of the same fixed selector
and any finite segment of its fixed complete field. -/
theorem topCollision_no_fixed_selectedNullaryAttachment (D : Family) (i : Fin 3) (upper : Bool)
    (u : (withMinimumCollisions D).moduli 0 ![] 0) (t : ℝ) :
    Φ t (topCollisionTarget i upper).tree.eval ≠ selectedNullaryMarkedEval D u := by
  rw [(topCollisionTarget_eval i upper).1, selectedNullaryMarkedEval_eq_minimum,
    trineAdaptiveField_adapted.flow_apply_of_mfderiv_eq_zero (trineShearMorsePoint_critical 3)]
  intro h
  have he := congrArg trineShearMorseFunction h
  rw [trineShearMorsePoint_value, trineShearMorsePoint_value] at he
  norm_num at he

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
