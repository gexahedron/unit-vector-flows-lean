module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumAttachedCoordinate
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumBoundary
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveTopCommonBoundary
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumBoundary
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumQuotient

/-! The minimum physical chart has the same two phase sectors, with each
length-zero seam interior and its infinite neck at the curvature end. -/

public noncomputable section

open Function Set Topology TauCeti

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

abbrev SharedMinimumAttachedClassInterior (B : IntegralTrineRelativeSecondHomology) :=
  Σ i : {i : Fin 3 // trineDiagonalBasis i = B}, SharedMinimumAttachedInterior i.val

private def attachedMinimumHomeomorph (B : IntegralTrineRelativeSecondHomology) :
    SharedMinimumAttachedClassInterior B ≃ₜ MinimumInterior B := by
  let fibre (i : Fin 3) := (sharedMinimumAttachedPhaseHomeomorph i).trans (fibreHomeomorphPhase i).symm
  let e := Equiv.sigmaCongrRight
    (fun i : {i : Fin 3 // trineDiagonalBasis i = B} ↦ (fibre i.val).toEquiv)
  refine ⟨e, ?_, ?_⟩
  · apply continuous_sigma
    intro i
    exact (continuous_sigmaMk (i := i)).comp (fibre i.val).continuous
  · apply continuous_sigma
    intro i
    exact (continuous_sigmaMk (i := i)).comp (fibre i.val).symm.continuous

theorem sharedMinimumAttachedCompactification :
    PSS.BoundaryCompactification SharedMinimumAttachedClassInterior minimumEndClass :=
  compactification_transport attachedMinimumHomeomorph (Equiv.refl _) (fun _ ↦ rfl)
    minimumBoundaryCompactification

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
