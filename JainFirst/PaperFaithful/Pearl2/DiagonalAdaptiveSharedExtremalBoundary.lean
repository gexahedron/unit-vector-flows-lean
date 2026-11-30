module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumAttachedBroken
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedTopAttachedBroken
public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveSharedMinimumNeckLimits
import all JainFirst.PaperFaithful.Pearl.FiniteCounts

/-! The two extreme expected-one diagonal slots supply the pair of
compactification and gluing clauses of the same selected operation family. -/

public noncomputable section

open TauCeti
open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryOperationSelection

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

/-- Exact slotwise instances of the paper's compactification and
class-preserving gluing clauses for the single shared selector. -/
theorem sharedExtremalBoundaryRealizations (D : Family) :
    (PSS.BoundaryCompactification SharedMinimumAttachedClassInterior minimumEndClass ∧
      PSS.ClassPreservingGluing minimumEndClass ((withSharedRigidBinary D).brokenClass ![0] 0)) ∧
    (PSS.BoundaryCompactification SharedTopAttachedClassInterior (sharedTopAttachedEndClass D) ∧
      PSS.ClassPreservingGluing (sharedTopAttachedEndClass D) ((withSharedRigidBinary D).brokenClass ![3] 3)) :=
  ⟨⟨sharedMinimumAttachedCompactification,
      ⟨sharedMinimumAttachedEndsEquivBroken D, fun a ↦ (sharedMinimumAttachedEndsEquivBroken_class D a).symm⟩⟩,
    ⟨sharedTopAttachedCompactification D,
      ⟨sharedTopAttachedEndsEquivBroken D, fun a ↦ (sharedTopAttachedEndsEquivBroken_class D a).symm⟩⟩⟩

/-- The shared selector's two complete diagonal quadratic coefficients
vanish class by class, including both ordered curvature placements. -/
theorem sharedExtremalQuadraticCoefficients_zero (D : Family) (hf : (withSharedRigidBinary D).FiniteFibres) :
    ((withSharedRigidBinary D).counts hf).quadraticCoefficient (fun _ ↦ ()) ![0] 0 = 0 ∧
    ((withSharedRigidBinary D).counts hf).quadraticCoefficient (fun _ ↦ ()) ![3] 3 = 0 := by
  let : ∀ n x z, Finite ((withSharedRigidBinary D).moduli n x z) := hf
  constructor
  · rw [← (withSharedRigidBinary D).broken_count hf]
    exact PSS.classCount_zero_of_boundaryEven _
      (PSS.boundaryEven_of_compactification _ _ (sharedMinimumAttached_actualBoundary D))
  · rw [← (withSharedRigidBinary D).broken_count hf]
    exact PSS.classCount_zero_of_boundaryEven _
      (PSS.boundaryEven_of_compactification _ _ (sharedTopAttached_actualBoundary D))

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
