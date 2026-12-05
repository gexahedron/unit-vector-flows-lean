module

public import JainFirst.Floer.GraphActiveHemisphereIntrinsicEvaluation
public import JainFirst.Floer.GraphDiscNativeEvaluationTransport
public import JainFirst.Floer.GraphDiscPhysicalOrbitProductSection
public import JainFirst.Floer.GraphStageDiscActiveMarkedProduct
public import JainFirst.Floer.GraphStageDiscActiveMarkedConstant
import all JainFirst.Floer.GraphActiveHemisphereIntrinsicEvaluation
import all JainFirst.Floer.GraphDiscNativeEvaluationTransport
import all JainFirst.Floer.GraphDiscPhysicalOrbitProductSection
import all JainFirst.Floer.GraphStageDiscActiveMarkedProduct
import all JainFirst.Floer.GraphStageDiscActiveMarkedConstant
import all JainFirst.Floer.GraphActiveDiscSliceNormalization
import all JainFirst.Floer.GraphActiveDiscPhysicalOrbit
import all JainFirst.Floer.GraphActiveDiscSlicedSection
import all JainFirst.Floer.GraphActiveDiscRegularity
import all JainFirst.Floer.GraphCliffordDiscSection
import all JainFirst.Floer.GraphDiscRightSliceNormalization
import all JainFirst.Floer.GraphDiscPiSlicedRegularity
import all JainFirst.Floer.RoundDiscProductLinearization
import all JainFirst.Floer.RoundDiscProductSection
import all JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.RoundDiscProductEquatorLiftedEvaluation

/-! Intrinsic evaluation on the exact two-dart section.  The physical
order of the darts is preserved whether the active hemisphere is the
left or right factor; only that factor is normalized. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Set TauCeti Topology
open JainFirst.Floer JainFirst.DiscSobolev
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3500000
set_option synthInstance.maxHeartbeats 150000

local instance graphStageDiscIntrinsicEvaluationProductSubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F₂" => EuclideanSpace ℝ (Fin 2)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "Pₘ" => roundTorusMovingHemisphereDiscNativePlanes
local notation "P꜀" => roundDiscEquatorNativePlanes
local notation "ι" => (fun z : Circle ↦ Subtype.val (roundDiscSphereEquatorPoint z))

/-- The unchanged canonical equator section has its literal circle lift. -/
def graphStageEquatorNativeEvaluation (hq : 2 < q) (a : Circle) :
    let d := graphStageActiveEquatorRegularSection hq a
    GraphDiscNativeEvaluation (𝓡 1) ι d.U d.map d.linearization := by
  refine Classical.choice ?_
  let d := graphStageActiveEquatorRegularSection hq a
  obtain ⟨U, eval, hU, h0, he0, hlift, hder, honto⟩ :=
    exists_roundDiscEquatorNativeLiftedEvaluation hq a
  let e : GraphDiscNativeEvaluation (𝓡 1) ι Set.univ d.map d.linearization := {
    region := U, open_region := hU, zero_mem := h0,
    region_subset := fun _ _ ↦ Set.mem_univ _, centre := a,
    centre_map := (congrFun (roundDiscEquatorNativeMap_zero hq a) 1).symm,
    evaluation := eval, evaluation_zero := he0,
    lift := hlift, derivative := fderiv ℝ eval 0,
    hasFDerivAt_zero := hder, kernel_onto := honto }
  exact ⟨e.restrictBase d.U d.open_U (d.core_subset d.zero_core)⟩

/-- Exact native pair evaluation when the original left dart is active. -/
def graphStageActivePairNativeEvaluationLeft (hq : 2 < q) (k : Bool) (a c : Circle) :
    let da := graphCliffordActivePhysicalSlicedSection hq k a
    let dc := graphStageActiveEquatorRegularSection hq c
    let d := graphDiscProductPhysicalSlicedSectionLeft
      (graphCliffordFactorPlanes true) P꜀ TiltedTorus.sphereStructure TiltedTorus.sphereStructure
      (graphCliffordFactorMap hq k a true 0) (roundDiscSphereEquatorPoint c).val
      roundDiscSphereEquator roundDiscSphereEquator 3 1 da dc
    GraphDiscNativeEvaluation (X := d.normalization.slice.ker) ((𝓡 1).prod (𝓡 1)) (Prod.map ι ι)
      (Subtype.val ⁻¹' d.U) (fun x z ↦ d.map x.val z)
      (d.linearization.comp d.normalization.slice.ker.subtypeL) := by
  let da := graphCliffordActivePhysicalSlicedSection hq k a
  let dc := graphStageActiveEquatorRegularSection hq c
  let d := graphDiscProductPhysicalSlicedSectionLeft
    (graphCliffordFactorPlanes true) P꜀ TiltedTorus.sphereStructure TiltedTorus.sphereStructure
    (graphCliffordFactorMap hq k a true 0) (roundDiscSphereEquatorPoint c).val
    roundDiscSphereEquator roundDiscSphereEquator 3 1 da dc
  let σ := (graphActiveHemisphereDiscNormalization hq).slice
  let G := roundDiscProductSliceEquiv (Q := P꜀) σ
  let T := (roundDiscProductLpEquiv (E := F₂) (F := F₂) (p := (q : ℝ≥0∞)) μ).symm
  let e := ((graphCliffordActiveNativeEvaluation hq k a).prod
    (graphStageEquatorNativeEvaluation hq c)).sourceEquiv
      (X' := d.normalization.slice.ker) G T
  exact e.restrictBase (Subtype.val ⁻¹' d.U)
    (d.open_U.preimage continuous_subtype_val) (d.core_subset d.zero_core)

/-- Exact native pair evaluation when the original right dart is active. -/
def graphStageActivePairNativeEvaluationRight (hq : 2 < q) (k : Bool) (a c : Circle) :
    let dc := graphStageActiveEquatorRegularSection hq c
    let da := graphCliffordActivePhysicalSlicedSection hq k a
    let d := graphDiscProductPhysicalSlicedSectionRight
      P꜀ (graphCliffordFactorPlanes true) TiltedTorus.sphereStructure TiltedTorus.sphereStructure
      (roundDiscSphereEquatorPoint c).val (graphCliffordFactorMap hq k a true 0)
      roundDiscSphereEquator roundDiscSphereEquator 1 3 dc da
    GraphDiscNativeEvaluation (X := d.normalization.slice.ker) ((𝓡 1).prod (𝓡 1)) (Prod.map ι ι)
      (Subtype.val ⁻¹' d.U) (fun x z ↦ d.map x.val z)
      (d.linearization.comp d.normalization.slice.ker.subtypeL) := by
  let dc := graphStageActiveEquatorRegularSection hq c
  let da := graphCliffordActivePhysicalSlicedSection hq k a
  let d := graphDiscProductPhysicalSlicedSectionRight
    P꜀ (graphCliffordFactorPlanes true) TiltedTorus.sphereStructure TiltedTorus.sphereStructure
    (roundDiscSphereEquatorPoint c).val (graphCliffordFactorMap hq k a true 0)
    roundDiscSphereEquator roundDiscSphereEquator 1 3 dc da
  let σ := (graphActiveHemisphereDiscNormalization hq).slice
  let G := graphStageActiveRightSliceEquiv (P := P꜀) σ
  let T := (roundDiscProductLpEquiv (E := F₂) (F := F₂) (p := (q : ℝ≥0∞)) μ).symm
  let e := ((graphStageEquatorNativeEvaluation hq c).prod
    (graphCliffordActiveNativeEvaluation hq k a)).sourceEquiv
      (X' := d.normalization.slice.ker) G T
  exact e.restrictBase (Subtype.val ⁻¹' d.U)
    (d.open_U.preimage continuous_subtype_val) (d.core_subset d.zero_core)

end JainFirst.NativeInterface.V2
