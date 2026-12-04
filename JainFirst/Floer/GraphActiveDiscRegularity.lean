module

public import JainFirst.Floer.GraphDiscSectionRegularity
public import JainFirst.Floer.GraphCliffordDiscSection
public import JainFirst.Floer.RoundTrineDiscOffShellChart
public import JainFirst.Floer.RoundTrineDiscAmbientFredholm
import all JainFirst.Floer.GraphCliffordDiscSection
import all JainFirst.Floer.RoundTrineDiscOffShellChart
import all JainFirst.Floer.RoundTrineDiscAmbientFredholm
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscFrameRead
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscNativeSection
import all JainFirst.Floer.RoundDiscProductEquatorNativeFredholm
import all JainFirst.Native.TrineDiscEvaluationHomeomorph

/-!
# Actual regular sections of the active graph-disc factors

The scalar hemisphere and constant equator certificates refer to the
same previously constructed physical section.  The trine construction
retains the nonlinear chart and its actual derivative together.  The
indices are respectively three, one, and five on the original full
completed sources, before imposing a marked slice.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 120000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation:max "W(" P ")" => RealCompactDiscW1p (p := (q : ℝ≥0∞)) P

/-- The literal full derivative of the retained scalar physical section. -/
def graphCliffordFactorLinearization (moving : Bool) :
    W(graphCliffordFactorPlanes moving) →L[ℝ] Lp F q μ := by
  cases moving
  · exact roundDiscEquatorNativeResidual
  · exact roundTorusMovingHemisphereDiscNativeResidual

/-- Both hemispheres, every phase, and every inactive equator use the
actual nonlinear section and its true full Cartesian derivative. -/
def graphCliffordFactorRegularSection (hq : 2 < q) (k : Bool) (a : Circle)
    (moving : Bool) :
    GraphDiscRegularSection (p := (q : ℝ≥0∞)) (graphCliffordFactorPlanes moving)
      TiltedTorus.sphereStructure (graphCliffordFactorMap hq k a moving 0)
      roundDiscSphereEquator (if moving then 3 else 1) := by
  refine {
    toGraphDiscSection := graphCliffordFactorSection hq k a moving
    linearization := graphCliffordFactorLinearization moving
    hasFDerivAt_zero := ?_
    fredholm := ?_
    surjective := ?_
    index_eq := ?_
  }
  · cases moving
    · exact (roundDiscEquatorNativeResidual (q := q)).hasFDerivAt
    · exact hasFDerivAt_roundTorusMovingHemisphereDiscNativeSection hq
  · cases moving
    · exact (roundDiscEquatorNativeResidual_regular hq).1
    · exact (roundTorusMovingHemisphereDiscNativeResidual_regular hq).1
  · cases moving
    · exact (roundDiscEquatorNativeResidual_regular hq).2.2
    · exact (roundTorusMovingHemisphereDiscNativeResidual_regular hq).2.2
  · cases moving
    · exact (roundDiscEquatorNativeResidual_regular hq).2.1
    · exact (roundTorusMovingHemisphereDiscNativeResidual_regular hq).2.1

/-- The active trine branch at every original marked point has a genuine
physical section whose actual full derivative is onto of index five. -/
theorem exists_graphActiveTrineDiscRegularSection (hq : 2 < q)
    (i : Fin 3) (a : TrineLevel) :
    Nonempty (GraphDiscRegularSection (p := (q : ℝ≥0∞)) (roundTrineAmbientPlanes i)
      triangleProductStructure (fun z ↦ (triangleClassMarkedSection i a).map.val z)
      triangle 5) := by
  let g := trineEvaluationRotation i a
  obtain ⟨d⟩ := exists_roundTrineDiscOffShellChart hq i g
  obtain ⟨hF, hI, hS⟩ := roundTrineAmbientResidualL_regular hq i
  refine ⟨{
    U := d.U, core := d.core, map := d.map, frame := d.frame,
    residual := roundTrineDiscAmbientResidual hq i d.e,
    open_U := d.open_U, zero_core := d.zero_core, core_subset := d.core_subset,
    core_dense := d.core_dense, map_zero := ?_, tube := d.tube,
    boundary := fun x hx w ↦ (d.frame_tangent x hx w).choose,
    core_smooth := d.core_smooth, residual_smooth := d.residual_smooth,
    residual_zero := d.residual_zero, residual_physical := d.residual_physical,
    linearization := roundTrineAmbientResidualL i,
    hasFDerivAt_zero := d.residual_derivative,
    fredholm := hF, surjective := hS, index_eq := hI
  }⟩
  rw [d.map_zero]
  exact funext fun z ↦ (triangleRotatedReference_apply i g z).symm

end JainFirst.NativeInterface.V2
