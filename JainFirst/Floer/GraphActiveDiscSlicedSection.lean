module

public import JainFirst.Floer.GraphActiveDiscRegularity
public import JainFirst.Floer.GraphActiveDiscSliceNormalization
public import JainFirst.Floer.GraphDiscSlicedRegularSection
import all JainFirst.Floer.GraphActiveDiscRegularity
import all JainFirst.Floer.GraphActiveDiscSliceNormalization
import all JainFirst.Floer.GraphDiscSlicedRegularSection
import all JainFirst.Floer.RoundTrineDiscOffShellChart
import all JainFirst.Floer.RoundTrineDiscAmbientFredholm
import all JainFirst.Native.TrineDiscEvaluationHomeomorph

/-!
# Physical active sections with their original marked-source directions

The full derivative and the genuine infinitesimal conformal directions
are constructed in a single datum. The resulting sliced operator is the
restriction of that same physical nonlinear section.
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

/-- The selected hemisphere's actual regular section and original source
normalization, valid for either hemisphere and every original phase. -/
def graphCliffordActiveSlicedRegularSection (hq : 2 < q) (k : Bool) (a : Circle) :
    GraphDiscSlicedRegularSection (p := (q : ℝ≥0∞)) (graphCliffordFactorPlanes true)
      TiltedTorus.sphereStructure (graphCliffordFactorMap hq k a true 0)
      roundDiscSphereEquator 3 where
  toGraphDiscRegularSection := graphCliffordFactorRegularSection hq k a true
  normalization := graphActiveHemisphereDiscNormalization hq

/-- The active trine branch at every original marked point has a genuine
physical section whose actual full derivative is onto of index five. -/
theorem exists_graphActiveTrineDiscSlicedRegularSection (hq : 2 < q)
    (i : Fin 3) (a : TrineLevel) :
    Nonempty (GraphDiscSlicedRegularSection (p := (q : ℝ≥0∞)) (roundTrineAmbientPlanes i)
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
    fredholm := hF, surjective := hS, index_eq := hI,
    normalization := graphActiveTrineDiscNormalization hq i
  }⟩
  rw [d.map_zero]
  exact funext fun z ↦ (triangleRotatedReference_apply i g z).symm


end JainFirst.NativeInterface.V2
