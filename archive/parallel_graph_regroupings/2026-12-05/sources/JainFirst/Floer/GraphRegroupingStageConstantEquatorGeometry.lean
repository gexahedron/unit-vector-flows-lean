module

public import JainFirst.Floer.GraphRegroupingStageGeometryBranes
import all JainFirst.Floer.GraphRegroupingStageGeometryBranes
public import JainFirst.Floer.GraphRegroupingActiveGeometryCircle
public import JainFirst.Floer.GraphRegroupingConstantPairGeometry
public import JainFirst.Floer.GraphConstantDiscIntrinsicEquatorPair
import all JainFirst.Floer.GraphRegroupingConstantPairGeometry
import all JainFirst.Floer.GraphConstantDiscMarkedEquator
import all JainFirst.Floer.GraphConstantDiscMarkedEquatorPair
import all JainFirst.Floer.GraphCliffordDiscSection
import all JainFirst.Floer.GraphActiveDiscRegularity

/-! The literal old constant-equator pair retains its native marked
zero chart, completed operator and evaluation. Its physical clauses are
derived from the same scalar frames and exact product section. -/

public noncomputable section

open Function Manifold Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "P" => roundDiscEquatorNativePlanes 0
local notation "J₂" => discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure
local notation "S₂" => Set.prod roundDiscSphereEquator roundDiscSphereEquator

theorem graphRegroupingStageConstantEquator_geometry (hq : 2 < q) (a : Circle) :
    GraphRegroupingPhysicalClauses roundDiscEquatorEndpointBrane
      (graphConstantEquatorDiscMarkedSection hq a).toGraphDiscRegularSection.toGraphDiscSection := by
  have h := graphRegroupingCliffordFactor_geometry hq false a false
  exact ⟨h.boundary_tangent, h.state_variation, h.frame_bounds⟩

theorem graphRegroupingStageConstantEquatorPair_geometry (hq : 2 < q) (a b : Circle) :
    GraphRegroupingPhysicalClauses graphRegroupingStageEquatorPairBrane
      (graphConstantEquatorPairDiscMarkedSection hq a b).toGraphDiscRegularSection.toGraphDiscSection := by
  exact graphRegroupingConstantPair_physicalClauses P P
    TiltedTorus.sphereStructure TiltedTorus.sphereStructure
    (roundDiscSphereEquatorPoint a).val (roundDiscSphereEquatorPoint b).val
    roundDiscSphereEquator roundDiscSphereEquator 1 1
    roundDiscEquatorEndpointBrane roundDiscEquatorEndpointBrane
    (graphConstantEquatorDiscMarkedSection hq a) (graphConstantEquatorDiscMarkedSection hq b)
    (graphRegroupingStageConstantEquator_geometry hq a)
    (graphRegroupingStageConstantEquator_geometry hq b)
    contMDiff_roundDiscEquatorEndpointBrane contMDiff_roundDiscEquatorEndpointBrane

theorem exists_graphRegroupingStageConstantEquatorPairGeometry (hq : 2 < q) (y : S₂) :
    ∃ d : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) (P.prod P) J₂ y.val S₂ 2,
      GraphRegroupingPhysicalClauses graphRegroupingStageEquatorPairBrane
        d.toGraphDiscRegularSection.toGraphDiscSection ∧
      Nonempty (GraphDiscNativeEvaluation ((𝓡 1).prod (𝓡 1))
        (fun z : Circle × Circle ↦
          ((roundDiscSphereEquatorPoint z.1).val, (roundDiscSphereEquatorPoint z.2).val))
        d.U d.map d.linearization) := by
  obtain ⟨a, ha⟩ := surjective_roundDiscSphereEquatorPoint ⟨y.val.1, y.property.1⟩
  obtain ⟨b, hb⟩ := surjective_roundDiscSphereEquatorPoint ⟨y.val.2, y.property.2⟩
  have hy : y.val = ((roundDiscSphereEquatorPoint a).val, (roundDiscSphereEquatorPoint b).val) :=
    Prod.ext (congrArg Subtype.val ha).symm (congrArg Subtype.val hb).symm
  rw [hy]
  exact ⟨graphConstantEquatorPairDiscMarkedSection hq a b,
    graphRegroupingStageConstantEquatorPair_geometry hq a b,
    graphConstantEquatorPairDiscMarkedSection_nativeEvaluation hq a b⟩

end JainFirst.NativeInterface.V2
