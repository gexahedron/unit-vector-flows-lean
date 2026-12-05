module

public import JainFirst.Floer.GraphDiscEndpointProductGeometry
public import JainFirst.Floer.GraphHemisphereDiscEndpointGeometry
public import JainFirst.Floer.GraphConstantDiscEndpointEquator
public import JainFirst.Floer.GraphDiscPhysicalOrbitProductSection
public import JainFirst.Floer.GraphStageDiscActiveMarkedConstant
import all JainFirst.Floer.GraphDiscPhysicalOrbitProductSection
import all JainFirst.Floer.GraphStageDiscActiveMarkedConstant
import all JainFirst.Floer.GraphActiveDiscPhysicalOrbit
import all JainFirst.Floer.GraphActiveDiscSlicedSection
import all JainFirst.Floer.GraphActiveDiscRegularity
import all JainFirst.Floer.GraphCliffordDiscSection
import all JainFirst.Floer.GraphCliffordDiscTube
import all JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.RoundDiscProductTrineEquatorBrane

/-!
# Physical endpoint geometry on the exact active two-dart sections

The pair section is precisely the one used by the original intrinsic
evaluation and marked-quotient construction. Its selected neighbourhood
and represented core project into the corresponding original factors.
Only the active factor carries the source normalization.
-/

public noncomputable section

open Complex Function Manifold Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 150000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "P꜀" => roundDiscEquatorNativePlanes
local notation "B" => roundDiscEquatorEndpointBrane
local notation "B₂" => graphDiscEndpointProductBrane B B

/-- Writing the constant centre explicitly leaves the entire canonical
equator geometry unchanged on the original active-edge factor. -/
theorem graphStageActiveEquatorEndpointGeometry (hq : 2 < q) (a : Circle) :
    GraphDiscEndpointGeometry B (graphStageActiveEquatorRegularSection hq a).toGraphDiscSection := by
  have h := graphCliffordConstantEndpointGeometry hq false a
  exact ⟨h.boundary_tangent, h.state_variation, h.frame_bounds⟩

/-- When the left dart is active, the unchanged normalized pair section
has the original product-brane tangent, actual state derivative and one
uniform two-sided physical frame bound. -/
theorem graphStageActivePairEndpointGeometryLeft (hq : 2 < q) (k : Bool) (a c : Circle) :
    let da := graphCliffordActivePhysicalSlicedSection hq k a
    let dc := graphStageActiveEquatorRegularSection hq c
    let d := graphDiscProductPhysicalSlicedSectionLeft
      (graphCliffordFactorPlanes true) P꜀ TiltedTorus.sphereStructure TiltedTorus.sphereStructure
      (graphCliffordFactorMap hq k a true 0) (roundDiscSphereEquatorPoint c).val
      roundDiscSphereEquator roundDiscSphereEquator 3 1 da dc
    GraphDiscEndpointGeometry B₂ d.toGraphDiscSection := by
  let da := graphCliffordActivePhysicalSlicedSection hq k a
  let dc := graphStageActiveEquatorRegularSection hq c
  let d := graphDiscProductPhysicalSlicedSectionLeft
    (graphCliffordFactorPlanes true) P꜀ TiltedTorus.sphereStructure TiltedTorus.sphereStructure
    (graphCliffordFactorMap hq k a true 0) (roundDiscSphereEquatorPoint c).val
    roundDiscSphereEquator roundDiscSphereEquator 3 1 da dc
  let hTube := exists_roundDiscProduct_tubularRealization da.open_U dc.open_U da.zero_core dc.zero_core
    da.core_subset dc.core_subset da.core_dense dc.core_dense da.tube dc.tube
  obtain ⟨_, _, _, _, hUi, hCi, _⟩ := hTube.choose_spec.choose_spec
  have hB : MDifferentiable (B).model (𝓡 2) (B).embedding :=
    contMDiff_roundDiscEquatorEndpointBrane.mdifferentiable (by simp)
  exact graphDiscEndpointProductGeometry B B hB hB da.toGraphDiscSection dc.toGraphDiscSection
    (graphCliffordActivePhysicalSlicedEndpointGeometry hq k a)
    (graphStageActiveEquatorEndpointGeometry hq c) d.toGraphDiscSection rfl HEq.rfl hUi hCi

/-- The right-active section keeps the physical dart order. The constant
left factor is not normalized, and its actual geometry is retained. -/
theorem graphStageActivePairEndpointGeometryRight (hq : 2 < q) (k : Bool) (a c : Circle) :
    let dc := graphStageActiveEquatorRegularSection hq c
    let da := graphCliffordActivePhysicalSlicedSection hq k a
    let d := graphDiscProductPhysicalSlicedSectionRight
      P꜀ (graphCliffordFactorPlanes true) TiltedTorus.sphereStructure TiltedTorus.sphereStructure
      (roundDiscSphereEquatorPoint c).val (graphCliffordFactorMap hq k a true 0)
      roundDiscSphereEquator roundDiscSphereEquator 1 3 dc da
    GraphDiscEndpointGeometry B₂ d.toGraphDiscSection := by
  let dc := graphStageActiveEquatorRegularSection hq c
  let da := graphCliffordActivePhysicalSlicedSection hq k a
  let d := graphDiscProductPhysicalSlicedSectionRight
    P꜀ (graphCliffordFactorPlanes true) TiltedTorus.sphereStructure TiltedTorus.sphereStructure
    (roundDiscSphereEquatorPoint c).val (graphCliffordFactorMap hq k a true 0)
    roundDiscSphereEquator roundDiscSphereEquator 1 3 dc da
  let hTube := exists_roundDiscProduct_tubularRealization dc.open_U da.open_U dc.zero_core da.zero_core
    dc.core_subset da.core_subset dc.core_dense da.core_dense dc.tube da.tube
  obtain ⟨_, _, _, _, hUi, hCi, _⟩ := hTube.choose_spec.choose_spec
  have hB : MDifferentiable (B).model (𝓡 2) (B).embedding :=
    contMDiff_roundDiscEquatorEndpointBrane.mdifferentiable (by simp)
  exact graphDiscEndpointProductGeometry B B hB hB dc.toGraphDiscSection da.toGraphDiscSection
    (graphStageActiveEquatorEndpointGeometry hq c)
    (graphCliffordActivePhysicalSlicedEndpointGeometry hq k a) d.toGraphDiscSection rfl HEq.rfl hUi hCi

end JainFirst.NativeInterface.V2
