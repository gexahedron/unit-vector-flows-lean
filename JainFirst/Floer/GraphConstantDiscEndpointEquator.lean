module

public import JainFirst.Floer.GraphDiscEndpointGeometry
public import JainFirst.Floer.GraphConstantDiscIntrinsicEquatorPair
public import JainFirst.Floer.RoundDiscProductEquatorCircleTangent
public import JainFirst.Floer.RoundDiscProductEquatorVariation
import all JainFirst.Floer.GraphDiscEndpointGeometry
import all JainFirst.Floer.GraphConstantDiscMarkedEquator
import all JainFirst.Floer.GraphActiveDiscRegularity
import all JainFirst.Floer.GraphCliffordDiscSection
import all JainFirst.Floer.GraphCliffordDiscTube
import all JainFirst.Floer.RoundDiscProductEquatorBoundaryFrame
import all JainFirst.Floer.RoundDiscProductEquatorPhysical
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube
import all JainFirst.Floer.RoundDiscProductConstantEquator
import all JainFirst.Floer.RoundDiscProductConstantNative
import all JainFirst.Floer.RoundDiscProductEquatorLiftedChart
import all JainFirst.Floer.RoundDiscProductTrineEquatorBrane
import all JainFirst.Floer.RoundDiscProductEquatorCircleTangent
import all JainFirst.Floer.RoundDiscProductEquatorVariation

/-!
# Physical geometry for the exact canonical constant equator

The original circle lift identifies the actual boundary tangent. The
already constructed physical state derivative and uniform inverse-frame
bounds apply on the canonical section's unchanged full neighbourhood.
The same retained marked section also carries its intrinsic evaluation.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "K" => closedBall (0 : ℂ) 1
local notation "P" => roundDiscEquatorNativePlanes 0
local notation "e" => (fun a : Circle ↦ Subtype.val (roundDiscSphereEquatorPoint a))

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "W" => RoundDiscEquatorNativeGraph (q := q)

/-- The literal inactive frame reads the tangent of the original circle
brane at its actual nonlinear boundary point. -/
theorem graphConstantDiscEndpointEquator_boundaryTangent (hq : 2 < q) (a : Circle)
    {x : W} (hx : x ∈ roundDiscEquatorNativeRegion hq) (w : Circle)
    (v : TangentSpace (𝓡 2) (roundDiscEquatorNativeMap hq a x w)) :
    roundDiscEquatorNativeFrame hq a x w v ∈ roundDiscEquatorNativePlanes w ↔
      roundDiscEquatorEndpointBrane.TangentAt (roundDiscEquatorNativeMap hq a x w) v := by
  let c := (roundDiscEquatorModelLinear
    (roundDiscEquatorNativeValue hq x (circleInclusion w))).re
  let y := roundDiscEquatorCircleCurve a c
  have hY : e y = roundDiscEquatorNativeMap hq a x w :=
    (roundDiscEquatorCircleCurve_embed a c).trans
      (roundDiscEquatorNativeMap_real_boundary hq a x w).symm
  have hPoint : roundDiscEquatorEndpointBrane.TangentAt (e y) v =
      roundDiscEquatorEndpointBrane.TangentAt (roundDiscEquatorNativeMap hq a x w) v :=
    congrArg (fun z : UnitSphere ↦ roundDiscEquatorEndpointBrane.TangentAt z (v : F)) hY
  apply (roundDiscEquatorNativeFrame_boundary hq a hx w v).trans
  rw [roundDiscEquatorRealPoint_tangent_range]
  exact (roundDiscEquatorEndpointBrane_tangentAt y v).trans (Iff.of_eq hPoint)

/-- Every inactive Clifford factor has all original physical endpoint
clauses, for either ambient hemisphere index and every original phase. -/
theorem graphCliffordConstantEndpointGeometry (hq : 2 < q) (k : Bool) (a : Circle) :
    GraphDiscEndpointGeometry roundDiscEquatorEndpointBrane
      (graphCliffordFactorSection hq k a false) := by
  let d := graphCliffordFactorSection hq k a false
  refine ⟨?_, ?_, ?_⟩
  · intro x hx w hw v
    exact graphConstantDiscEndpointEquator_boundaryTangent hq a
      (d.core_subset hx) ⟨w, hw⟩ v
  · intro x hx ξ v hξ hraw z hz
    exact roundDiscEquatorNativeVariation hq a (d.core_subset hx) v hξ hraw ⟨z, hz⟩
  · obtain ⟨C, hC, hbound⟩ := exists_roundDiscEquatorNativeFrame_bounds hq a
    exact ⟨C, hC, fun x hx z hz v ↦ hbound x hx ⟨z, hz⟩ v⟩

/-- The exact canonical constant marked section has all three physical
clauses in its original circle brane presentation. -/
theorem graphConstantEquatorDiscEndpointGeometry (hq : 2 < q) (a : Circle) :
    GraphDiscEndpointGeometry roundDiscEquatorEndpointBrane
      (graphConstantEquatorDiscMarkedSection hq a).toGraphDiscRegularSection.toGraphDiscSection := by
  have h := graphCliffordConstantEndpointGeometry hq false a
  exact ⟨h.boundary_tangent, h.state_variation, h.frame_bounds⟩

/-- At any original equator point, one retained marked constant section
carries both actual intrinsic evaluation and physical endpoint geometry. -/
theorem exists_graphConstantEquatorDiscEndpointSection (hq : 2 < q)
    (y : roundDiscSphereEquator) :
    ∃ d : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) P
      TiltedTorus.sphereStructure y.val roundDiscSphereEquator 1,
      Nonempty (GraphDiscNativeEvaluation (𝓡 1) e d.U d.map d.linearization) ∧
      GraphDiscEndpointGeometry roundDiscEquatorEndpointBrane
        d.toGraphDiscRegularSection.toGraphDiscSection := by
  obtain ⟨a, ha⟩ := surjective_roundDiscSphereEquatorPoint y
  rw [← ha]
  exact ⟨graphConstantEquatorDiscMarkedSection hq a,
    graphConstantEquatorDiscMarkedSection_nativeEvaluation hq a,
    graphConstantEquatorDiscEndpointGeometry hq a⟩

end JainFirst.NativeInterface.V2
