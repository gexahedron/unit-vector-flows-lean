module

public import JainFirst.Floer.GraphActiveDiscRegularity
import all JainFirst.Floer.GraphActiveDiscRegularity
import all JainFirst.Floer.GraphCliffordDiscSection
import all JainFirst.Floer.GraphCliffordDiscTube
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube

/-! Retain the original canonical equator section with its literal
constant centre, without a dependent cast of any physical field. -/

public noncomputable section

open Function Manifold Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal NNReal Manifold

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The same original native equator regular section, with the physical
constant centre written explicitly. Its map and residual are unchanged. -/
def graphStageActiveEquatorRegularSection (hq : 2 < q) (a : Circle) :
    GraphDiscRegularSection (p := (q : ℝ≥0∞)) roundDiscEquatorNativePlanes
      TiltedTorus.sphereStructure (fun _ ↦ (roundDiscSphereEquatorPoint a).val)
      roundDiscSphereEquator 1 := by
  let d := graphCliffordFactorRegularSection hq false a false
  exact {
    U := d.U, core := d.core, map := d.map, frame := d.frame, residual := d.residual,
    open_U := d.open_U, zero_core := d.zero_core, core_subset := d.core_subset,
    core_dense := d.core_dense, map_zero := roundDiscEquatorNativeMap_zero hq a,
    tube := d.tube, boundary := d.boundary, core_smooth := d.core_smooth,
    residual_smooth := d.residual_smooth, residual_zero := d.residual_zero,
    residual_physical := d.residual_physical, linearization := d.linearization,
    hasFDerivAt_zero := d.hasFDerivAt_zero, fredholm := d.fredholm,
    surjective := d.surjective, index_eq := d.index_eq }

end JainFirst.NativeInterface.V2
