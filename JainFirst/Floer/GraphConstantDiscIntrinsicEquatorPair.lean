module

public import JainFirst.Floer.GraphConstantDiscMarkedEquatorPair
public import JainFirst.Floer.GraphConstantDiscMarkedEquatorEvaluation
public import JainFirst.Floer.GraphDiscNativeEvaluationTransport
import all JainFirst.Floer.GraphConstantDiscMarkedEquatorPair
import all JainFirst.Floer.GraphConstantDiscMarkedPair
import all JainFirst.Floer.GraphConstantDiscMarkedEquator
import all JainFirst.Floer.RoundDiscProductConstantEquator
import all JainFirst.Floer.RoundDiscProductLinearization
import all JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.RoundDiscProductDomain
import all JainFirst.Floer.RoundDiscProductRawCoordinates

/-!
# The same constant equator pair has intrinsic marked evaluation

The canonical paired section is kept literally. Its two original circle
evaluations are combined in the original product chart and pulled back
through exactly the bounded source and target equivalences used by its
physical product map and completed product operator.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 150000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "P" => roundDiscEquatorNativePlanes 0
local notation "E" => EuclideanSpace ℝ (Fin 2)
local notation "μ" => surfaceMeasure compactDiscNorm Floer.openDisc
local notation "J₂" => discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure
local notation "S₂" => ({y : UnitSphere × UnitSphere |
  y.1 ∈ roundDiscSphereEquator ∧ y.2 ∈ roundDiscSphereEquator})

/-- Package the already proved literal circle lift of the canonical
constant equator section, keeping its actual full completed operator. -/
theorem graphConstantEquatorDiscMarkedSection_nativeEvaluation (hq : 2 < q) (a : Circle) :
    let d := graphConstantEquatorDiscMarkedSection hq a
    Nonempty (GraphDiscNativeEvaluation (𝓡 1)
      (fun y : Circle ↦ (roundDiscSphereEquatorPoint y).val) d.U d.map d.linearization) := by
  let d := graphConstantEquatorDiscMarkedSection hq a
  obtain ⟨U, eval, hU, h0, hsub, he0, hlift, hder, honto⟩ :=
    graphConstantEquatorDiscMarkedSection_liftedEvaluation hq a
  exact ⟨{
    region := U
    open_region := hU
    zero_mem := h0
    region_subset := hsub
    centre := a
    centre_map := (congrFun d.map_zero 1).symm
    evaluation := eval
    evaluation_zero := he0
    lift := hlift
    derivative := fderiv ℝ eval 0
    hasFDerivAt_zero := hder
    kernel_onto := honto }⟩

/-- The fixed canonical equator-pair section has its actual product
circle-chart derivative onto on its identical coupled completed kernel. -/
theorem graphConstantEquatorPairDiscMarkedSection_nativeEvaluation
    (hq : 2 < q) (a b : Circle) :
    let d := graphConstantEquatorPairDiscMarkedSection hq a b
    Nonempty (GraphDiscNativeEvaluation ((𝓡 1).prod (𝓡 1))
      (fun y : Circle × Circle ↦
        ((roundDiscSphereEquatorPoint y.1).val, (roundDiscSphereEquatorPoint y.2).val))
      d.U d.map d.linearization) := by
  let d := graphConstantEquatorPairDiscMarkedSection hq a b
  obtain ⟨ea⟩ := graphConstantEquatorDiscMarkedSection_nativeEvaluation hq a
  obtain ⟨eb⟩ := graphConstantEquatorDiscMarkedSection_nativeEvaluation hq b
  let G := roundDiscProductDomainEquiv (p := (q : ℝ≥0∞))
    (fun _ : ℂ ↦ P) (fun _ : ℂ ↦ P)
  let T := (roundDiscProductLpEquiv (E := E) (F := E) (p := (q : ℝ≥0∞)) μ).symm
  let ev := (ea.prod eb).sourceEquiv G T
  exact ⟨ev.restrictBase d.U d.open_U (d.core_subset d.zero_core)⟩

/-- At any original point of the inactive equator-pair support, choose
one marked section together with its genuine intrinsic evaluation rank. -/
theorem exists_graphConstantEquatorPairDiscIntrinsicSection (hq : 2 < q) (y : S₂) :
    ∃ d : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) ((P).prod P) J₂ y.val S₂ 2,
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
    graphConstantEquatorPairDiscMarkedSection_nativeEvaluation hq a b⟩

end JainFirst.NativeInterface.V2
