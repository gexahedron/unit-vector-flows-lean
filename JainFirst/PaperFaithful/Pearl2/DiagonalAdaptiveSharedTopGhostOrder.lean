module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedUnarySourceDescent
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopSeamGromov
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedBinaryY
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopSeamDisc
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopSeamGromov
import all JainFirst.PaperFaithful.Pearl2.FirstUnaryMarkCollision
import all JainFirst.PaperFaithful.Pearl2.MiddleUnarySourcePhase
import all JainFirst.Floer.StableDiscs

/-! The ghost carries the actual output-first cyclic order after swapping
the exterior roles. The leaf node and all physical maps stay fixed. -/

public noncomputable section

open Complex Function Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.UnaryStrip

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryMarkCollision MiddleUnary

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2300000

private theorem sourcePhase_zero_shared : (sourcePhase 0 : ℂ) = -1 := by
  apply Complex.ext <;> norm_num [sourcePhase, phaseValue]

private theorem ghostSourcePhase (upper : Bool) :
    (ghostInputPosition upper : ℂ) = (sourcePhase (sharedBinaryCoefficient (nodeSlot upper)) : ℂ) := by
  cases upper <;> apply Complex.ext <;>
    norm_num [ghostInputPosition, posI, negI, sourcePhase, phaseValue, sharedBinaryCoefficient, nodeSlot]

private theorem ghostOppositeCoefficient (upper : Bool) :
    sharedBinaryCoefficient (nodeSlot (!upper)) = -sharedBinaryCoefficient (nodeSlot upper) := by
  cases upper <;> norm_num [sharedBinaryCoefficient, nodeSlot]

/-- A real Cayley translation reorders the two external roles while fixing their node. -/
def sharedTopGhostOrderGauge (upper : Bool) : DiscAutomorphism :=
  translateDisc (sharedBinaryCoefficient (nodeSlot upper))

/-- The moving output becomes the first point, the original first input
becomes the moving second point in the opposite sector, and the node stays one. -/
theorem sharedTopGhostOrder_points (upper : Bool) :
    (sharedTopGhostOrderGauge upper).toFun (ghostInputPosition upper : ℂ) = -1 ∧
      (sharedTopGhostOrderGauge upper).toFun (-1) = (ghostInputPosition (!upper) : ℂ) ∧
      (sharedTopGhostOrderGauge upper).toFun 1 = 1 := by
  let a := sharedBinaryCoefficient (nodeSlot upper)
  refine ⟨?_, ?_, translateDisc_one _⟩
  · rw [sharedTopGhostOrderGauge, ghostSourcePhase]
    simpa only [sub_zero, sourcePhase_zero_shared, a] using sharedUnaryTranslation_marks a 0
  · rw [sharedTopGhostOrderGauge, ghostSourcePhase, ghostOppositeCoefficient, ← sourcePhase_zero_shared]
    simpa only [zero_sub, neg_neg, a] using sharedUnaryTranslation_marks 0 (-a)

/-- In the two actual stable discs the root maps agree over the physical
closed source after the order change. Both leaves are the same normalized disc. -/
theorem sharedTopGhostOrder_maps (q : TrineLevel) (i : Fin 3) (upper : Bool) :
    EqOn (fun z : ℂ ↦ ((sharedSeamDisc q i upper).tree.component 0).toFun (z : OnePoint ℂ))
      (fun z : ℂ ↦ ((sharedSeamDisc q i (!upper)).tree.component 0).toFun
        ((sharedTopGhostOrderGauge upper).toFun z : OnePoint ℂ)) closedDisc ∧
      (sharedSeamDisc q i upper).tree.component 1 = (sharedSeamDisc q i (!upper)).tree.component 1 := by
  refine ⟨?_, ?_⟩
  · intro z _
    cases upper <;> rfl
  · rw [sharedSeamDisc_leaf, sharedSeamDisc_leaf]

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
