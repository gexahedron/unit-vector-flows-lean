module

public import JainFirst.Floer.GraphDiscPhysicalOrbitTransport
public import JainFirst.Floer.GraphActiveDiscSlicedSection
public import JainFirst.Floer.RoundTrineDiscPhysicalOrbit
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarPhysicalOrbit
import all JainFirst.Floer.GraphDiscPhysicalOrbit
import all JainFirst.Floer.GraphDiscPhysicalOrbitTransport
import all JainFirst.Floer.GraphActiveDiscSlicedSection
import all JainFirst.Floer.GraphActiveDiscSliceNormalization
import all JainFirst.Floer.GraphCliffordDiscTube
import all JainFirst.Floer.GraphCliffordDiscSection
import all JainFirst.Floer.GraphActiveDiscRegularity
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedOrbitRaw
import all JainFirst.Floer.RoundTrineDiscOffShellChart
import all JainFirst.Floer.RoundTrineDiscPhysicalOrbit
import all JainFirst.Floer.RoundTrineDiscAmbientSlice
import all JainFirst.Floer.RoundTrineDiscAmbientFredholm
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarPhysicalOrbit
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscScalarSlice
import all JainFirst.Floer.RoundDiscRawLinearCoordinates
import all JainFirst.Native.TrineDiscEvaluationHomeomorph

/-! The selected active trine and either hemisphere retain the actual
physical conformal source velocities, not merely two kernel vectors. -/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 120000

local notation "V" => TrineComplexCoordinates
local notation "T" => RoundTrineAmbientModel
local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "jet" => surfaceJet compactDiscNorm Floer.closedDisc

private local instance : Module ℝ V := Module.restrictScalars ℝ ℂ V
private local instance : NormedSpace ℝ V := NormedSpace.restrictScalars ℝ ℂ V

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- The moving trine's explicit smooth field equals the source velocity
of this very off-shell chart in its actual centre frame. -/
theorem graphActiveTrinePhysicalOrbit (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (d : RoundTrineDiscOffShellChart hq i g) (j : Fin 2) :
    GraphDiscPhysicalOrbit (roundTrineAmbientPlanes i) (d.map 0) (d.frame 0)
      (roundTrineDiscAmbientOrbit hq i j) (graphDiscMarkedSource j) := by
  let L := roundTrineAmbientLinear
  refine ⟨L.symm ∘ compactTrineSourceField (triangleFactorRotation i) j,
    L.symm.toContinuousLinearMap.contDiff.comp_contDiffOn
      (contDiff_compactTrineSourceField (triangleFactorRotation i) j).contDiffOn,
    roundTrineDiscAmbientOrbit_raw hq i j, ?_⟩
  intro z hz
  apply L.injective
  change L (L.symm (compactTrineSourceField (triangleFactorRotation i) j z)) = _
  rw [L.apply_symm_apply, d.frame_reference z (ball_subset_closedBall hz),
    roundTrineReference_withinDerivative i g (d.map 0) (d.core_smooth 0 d.zero_core)
      (congrFun d.map_zero) z (ball_subset_closedBall hz)]
  fin_cases j
  · exact compactTrineSourceField_zero (triangleFactorRotation i) z
  · exact compactTrineSourceField_one (triangleFactorRotation i) z

/-- Keep a supplied original trine chart, its actual section and its
physical conformal orbit data together for subsequent marked-chart work. -/
def graphActiveTrinePhysicalSlicedSectionOfChart (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (d : RoundTrineDiscOffShellChart hq i g) :
    GraphDiscPhysicalSlicedSection (p := (q : ℝ≥0∞)) (roundTrineAmbientPlanes i)
      triangleProductStructure (fun z ↦ (triangleRotatedReference i g).map.val z)
      triangle 5 := by
  obtain ⟨hF, hI, hS⟩ := roundTrineAmbientResidualL_regular hq i
  refine {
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
    normalization := graphActiveTrineDiscNormalization hq i,
    physical_orbit := ?_
  }
  · rw [d.map_zero]
    exact funext fun z ↦ (triangleRotatedReference_apply i g z).symm
  · intro j
    have h := graphActiveTrinePhysicalOrbit hq i g d j
    fin_cases j <;> exact h

/-- Every original active trine branch has one physical regular section
carrying both exact source automorphism directions. -/
theorem exists_graphActiveTrinePhysicalSlicedSection (hq : 2 < q) (i : Fin 3) (a : TrineLevel) :
    Nonempty (GraphDiscPhysicalSlicedSection (p := (q : ℝ≥0∞)) (roundTrineAmbientPlanes i)
      triangleProductStructure (fun z ↦ (triangleClassMarkedSection i a).map.val z)
      triangle 5) := by
  obtain ⟨d⟩ := exists_roundTrineDiscOffShellChart hq i (trineEvaluationRotation i a)
  exact ⟨graphActiveTrinePhysicalSlicedSectionOfChart hq i (trineEvaluationRotation i a) d⟩

/-- Read the original scalar hemisphere orbit in its actual real sphere
frame, retaining all three original completed raw slots. -/
theorem graphActiveHemisphereNativePhysicalOrbit (hq : 2 < q) (a : Circle) (j : Fin 2) :
    GraphDiscPhysicalOrbit roundTorusMovingHemisphereDiscNativePlanes
      (roundTorusMovingHemisphereDiscNativeMap hq a 0)
      (roundTorusMovingHemisphereDiscNativeFrame hq a 0)
      (roundTorusMovingHemisphereDiscNativeEquiv.symm
        (roundTorusMovingHemisphereDiscScalarOrbit hq j)) (graphDiscMarkedSource j) := by
  let L := roundDiscEquatorModelLinear
  let G := roundTorusMovingHemisphereDiscNativeEquiv (q := q)
  let x := roundTorusMovingHemisphereDiscScalarOrbit hq j
  let y := G.symm x
  let ξ := roundTorusMovingHemisphereDiscScalarOrbitField j
  have hξ : ContDiffOn ℝ ∞ ξ closedDisc :=
    ((differentiable_roundTorusMovingHemisphereDiscScalarOrbitField j).contDiff.restrict_scalars ℝ).contDiffOn
  refine ⟨L.symm ∘ ξ, L.symm.toContinuousLinearMap.contDiff.comp_contDiffOn hξ, ?_, ?_⟩
  · have h := compactDiscRawSlotMapLp_represented L.symm.toContinuousLinearMap x.val hξ
      (roundTorusMovingHemisphereDiscScalarOrbit_spec hq j).1
    have hv : (G y).val = compactDiscRawSlotMapLp L.toContinuousLinearMap y.val := rfl
    rw [G.apply_symm_apply] at hv
    rw [hv, compactDiscRawSlotMapLp_symm_left] at h
    exact h
  · intro z hz
    simpa only [L, ξ, Function.comp_apply, graphDiscMarkedSource,
      roundTorusMovingHemisphereDiscSourceField] using
      (roundTorusMovingHemisphereDiscMovingOrbit_read hq a j ⟨z, ball_subset_closedBall hz⟩).symm

/-- Both hemispheres and every phase use the same genuine marked-source
vectors; the reciprocal target rotation uses its inverse physical frame. -/
theorem graphActiveHemispherePhysicalOrbit (hq : 2 < q) (k : Bool) (a : Circle) (j : Fin 2) :
    let d := graphCliffordActiveSlicedRegularSection hq k a
    GraphDiscPhysicalOrbit (p := (q : ℝ≥0∞)) (graphCliffordFactorPlanes true)
      (d.map 0) (d.frame 0) (graphDiscNormalizationOrbit d.normalization j)
      (graphDiscMarkedSource j) := by
  cases k
  · have h := graphActiveHemisphereNativePhysicalOrbit hq a j
    fin_cases j <;> exact h
  · have h := graphDiscTargetPhysicalOrbit
      (TiltedTorus.sphereRotation roundTorusMovingHemisphereDiscReciprocalRotation)
      roundTorusMovingHemisphereDiscNativePlanes
      (roundTorusMovingHemisphereDiscNativeMap hq a⁻¹ 0)
      (roundTorusMovingHemisphereDiscNativeCore_smooth hq a⁻¹
        (roundTorusMovingHemisphereDiscNative_tubularRealization hq a⁻¹).2.1)
      (roundTorusMovingHemisphereDiscNativeFrame hq a⁻¹ 0) _ _
      (graphActiveHemisphereNativePhysicalOrbit hq a⁻¹ j)
    fin_cases j <;> exact h

/-- The original physical hemisphere section together with its actual
two source orbits and unchanged full/sliced regular derivative. -/
def graphCliffordActivePhysicalSlicedSection (hq : 2 < q) (k : Bool) (a : Circle) :
    GraphDiscPhysicalSlicedSection (p := (q : ℝ≥0∞)) (graphCliffordFactorPlanes true)
      TiltedTorus.sphereStructure (graphCliffordFactorMap hq k a true 0)
      roundDiscSphereEquator 3 where
  toGraphDiscSlicedRegularSection := graphCliffordActiveSlicedRegularSection hq k a
  physical_orbit := graphActiveHemispherePhysicalOrbit hq k a

end JainFirst.NativeInterface.V2
