module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopAttachedCoordinate
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCollisionBoundaryInterface
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonBoundary
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopLocalCompact

/-! Compact charts with the zero-length seam in the interior and the
infinite physical neck as the corresponding boundary point. -/

public noncomputable section

open Function Set Topology TauCeti

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open AdaptiveUnary FirstUnaryOperationSelection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2700000

/-- The index retains the exact integral class of the physical leaf. -/
abbrev SharedTopAttachedClassInterior (B : IntegralTrineRelativeSecondHomology) :=
  Σ i : {i : Fin 3 // trineDiagonalBasis i = B}, SharedTopAttachedInterior i.val

private def attachedClassHomeomorph (B : IntegralTrineRelativeSecondHomology) :
    SharedTopAttachedClassInterior B ≃ₜ TopSelectedInterior B := by
  let e := Equiv.sigmaCongrRight
    (fun i : {i : Fin 3 // trineDiagonalBasis i = B} ↦ (sharedTopAttachedPhaseHomeomorph i.val).toEquiv)
  refine ⟨e, ?_, ?_⟩
  · apply continuous_sigma
    intro i
    exact (continuous_sigmaMk (i := i)).comp (sharedTopAttachedPhaseHomeomorph i.val).continuous
  · apply continuous_sigma
    intro i
    exact (continuous_sigmaMk (i := i)).comp (sharedTopAttachedPhaseHomeomorph i.val).symm.continuous

/-- Each class has its finite Morse cuts and the two ordered
infinite-neck ends. The corresponding selected pairs are identified separately. -/
abbrev SharedTopAttachedEnds (D : Family) := Σ i : Fin 3, TopFiniteEnd D i ⊕ Bool

def sharedTopAttachedEndClass (D : Family) (e : SharedTopAttachedEnds D) :
    IntegralTrineRelativeSecondHomology := trineDiagonalBasis e.1

private def oldChartEnds (D : Family) : SharedTopAttachedEnds D ≃ TopSelectedPhysicalEnds D :=
  Equiv.sigmaCongrRight fun i ↦ Equiv.sumCongr (Equiv.refl _)
    (Equiv.ofInjective (topCollisionTarget i) (topCollisionTarget_injective i))

/-- The actual chosen top one-disc and finite-neck carriers have a
classwise compact one-manifold chart. The analytic interpretations of
the two chart ends are the corresponding physical limits. -/
theorem sharedTopAttachedCompactification (D : Family) :
    PSS.BoundaryCompactification SharedTopAttachedClassInterior (sharedTopAttachedEndClass D) :=
  compactification_transport attachedClassHomeomorph (oldChartEnds D) (fun _ ↦ rfl)
    (topSelectedBoundaryCompactification D)

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
