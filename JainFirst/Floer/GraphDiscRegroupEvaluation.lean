module

public import JainFirst.Floer.GraphDiscNativeEvaluationTransport
public import JainFirst.Floer.GraphDiscRegroupMarkedChart
import all JainFirst.Floer.GraphDiscNativeEvaluation
import all JainFirst.Floer.GraphDiscRegroupMarkedChart

/-!
# Intrinsic evaluation under the actual source regrouping

The source equivalence in this file is the very equivalence used by the
physical section and its operator.  The derivative is composed with that
equivalence; its kernel preimages are transported by the inverse.  The
intrinsic target chart and its physical lift are preserved literally.
-/

@[expose] public noncomputable section

open Function Manifold Set Topology
open scoped Manifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {X X' Y Y' F H N M : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup X'] [NormedSpace ℝ X']
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup Y'] [NormedSpace ℝ Y']
  [NormedAddCommGroup F] [NormedSpace ℝ F]
  [TopologicalSpace H] [TopologicalSpace N] [ChartedSpace H N]

/-- The sliced operator after regrouping is the conjugate of the same
sliced operator before regrouping.  This identity does not choose a new
normalization or a new kernel representative. -/
theorem graphDiscRegroupSlicedDerivative_eq
    (G : X' ≃L[ℝ] X) (T : Y ≃L[ℝ] Y')
    (σ : X →L[ℝ] (ℝ × ℝ)) (A : X →L[ℝ] Y) :
    (T.toContinuousLinearMap.comp (A.comp G.toContinuousLinearMap)).comp
        (σ.comp G.toContinuousLinearMap).ker.subtypeL =
      T.toContinuousLinearMap.comp
        ((A.comp σ.ker.subtypeL).comp
          (graphDiscRegroupSliceEquiv G σ).toContinuousLinearMap) := by
  ext x
  rfl

end JainFirst.NativeInterface.V2
