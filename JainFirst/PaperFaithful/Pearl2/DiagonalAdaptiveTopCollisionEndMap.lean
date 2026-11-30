module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionWholeBroken
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionWholeBroken
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionBinarySelection
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopLocalCompact

/-! The boundary equivalence sends each physical end to its specified actual pieces. -/

public noncomputable section

open Set
open scoped Classical

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryOperationSelection

set_option backward.isDefEq.respectTransparency false

theorem topSelectedPhysicalEndEquivBroken_finite (D : Family) (i : Fin 3) (a : TopFiniteEnd D i) :
    topSelectedPhysicalEndEquivBroken D ⟨i, .inl a⟩ =
      ((topUnaryBrokenComparison D).symm a.val).val := by
  change ((topUnaryBrokenComparison D).symm
    (topWholeUnaryBrokenEquiv D (i, (finiteEndEquiv D i).symm a))).val = _
  have h := congrArg Subtype.val ((finiteEndEquiv D i).apply_symm_apply a)
  change topWholeUnaryBrokenEquiv D (i, (finiteEndEquiv D i).symm a) = a.val at h
  rw [h]

theorem topSelectedPhysicalEndEquivBroken_collision (D : Family) (i : Fin 3) (upper : Bool) :
    topSelectedPhysicalEndEquivBroken D ⟨i, .inr ⟨topCollisionTarget i upper, mem_range_self upper⟩⟩ =
      topCurvatureBroken D i upper := by
  let e := Equiv.ofInjective (topCollisionTarget i) (topCollisionTarget_injective i)
  change (topCurvatureBrokenEquiv D (i, e.symm (e upper))).val = _
  rw [Equiv.symm_apply_apply]
  rfl

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
