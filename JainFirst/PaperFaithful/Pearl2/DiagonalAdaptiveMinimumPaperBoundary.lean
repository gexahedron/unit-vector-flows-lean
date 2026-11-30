module

public import JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumActualBoundary
import all JainFirst.PaperFaithful.Pearl2.DiagonalAdaptiveMinimumExhaustion
import all JainFirst.PaperFaithful.Pearl.FiniteCounts
import all JainFirst.PSSClassCounts

/-! The minimum compactification in the paper's quadratic count interface. -/

public noncomputable section

open JainFirst.Floer

namespace JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum

open FirstUnaryOperationSelection

/-- The entire broken carrier at the fixed minimum is finite, independently
of finiteness of the supplied complement. -/
theorem selectedMinimumBroken_finite (D : Family) :
    Finite ((withMinimumCollisions D).Broken ![0] 0) := by
  let : Finite NewAntipodalTrajectory := Finite.of_equiv Bool (sectorTail 0)
  exact Finite.of_equiv MinimumEnd (minimumEndEquivBroken D)

/-- In every integral class, the complete fixed minimum boundary contributes
zero to the group-ring count. This includes both curvature insertions. -/
theorem selectedMinimumBrokenCount_zero (D : Family) :
    let : Finite ((withMinimumCollisions D).Broken ![0] 0) := selectedMinimumBroken_finite D
    modTwoClassCount ((withMinimumCollisions D).brokenClass ![0] 0) = 0 := by
  let : Finite ((withMinimumCollisions D).Broken ![0] 0) := selectedMinimumBroken_finite D
  exact PSS.classCount_zero_of_boundaryEven _
    (PSS.boundaryEven_of_compactification MinimumActualInterior _ (minimumActualBoundaryCompactification D))

/-- The paper's quadratic identity in the actual expected-one minimum slot. -/
theorem selectedMinimumQuadraticCoefficient_zero (D : Family) (hf : (withMinimumCollisions D).FiniteFibres) :
    ((withMinimumCollisions D).counts hf).quadraticCoefficient (fun _ ↦ ()) ![0] 0 = 0 := by
  rw [← (withMinimumCollisions D).broken_count hf ![0] 0]
  exact selectedMinimumBrokenCount_zero D

end JainFirst.PaperFaithful.Pearl2.DiagonalMorse.AdaptiveMinimum
