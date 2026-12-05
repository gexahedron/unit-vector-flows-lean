module

public import JainFirst.Floer.GraphConstantDiscEndpointEquator
public import JainFirst.Floer.GraphDiscEndpointProductGeometry
import all JainFirst.Floer.GraphDiscEndpointBranes
import all JainFirst.Floer.GraphConstantDiscMarkedEquatorPair
import all JainFirst.Floer.GraphConstantDiscMarkedPair
import all JainFirst.Floer.GraphConstantDiscMarkedEquator
import all JainFirst.Floer.RoundDiscProductTube
import all JainFirst.Floer.RoundDiscProductTrineEquatorBrane
import all JainFirst.Floer.RoundDiscProductConstantNative
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube

/-!
# The original inactive equator pair as one physical endpoint

The paired section is exactly the canonical marked section already
equipped with its product circle-chart evaluation. The physical clauses
use its same selected product tube and its same product frame; no new
section or product neighbourhood is chosen independently.
-/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 150000

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "P" => roundDiscEquatorNativePlanes 0
local notation "J₂" => discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure
local notation "S₂" => Set.prod roundDiscSphereEquator roundDiscSphereEquator
local notation "B₁" => roundDiscEquatorEndpointBrane
local notation "B₂" => graphDiscEndpointProductBrane B₁ B₁

/-- The product intrinsic carrier parametrizes the literal original
equator-pair support of the inactive graph edge. -/
theorem graphConstantDiscEndpointEquatorPairBrane_support : (B₂).support = S₂ := by
  rw [graphDiscEndpointProductBrane_support, roundDiscEquatorEndpointBrane_support]
  rfl

/-- The canonical marked equator pair has all three physical clauses
on the very same product tube used by its original support chart. -/
theorem graphConstantEquatorPairDiscEndpointGeometry (hq : 2 < q) (a b : Circle) :
    GraphDiscEndpointGeometry B₂
      (graphConstantEquatorPairDiscMarkedSection hq a b).toGraphDiscRegularSection.toGraphDiscSection := by
  let d := graphConstantEquatorDiscMarkedSection hq a
  let e := graphConstantEquatorDiscMarkedSection hq b
  let hTube := exists_roundDiscProduct_tubularRealization d.open_U e.open_U d.zero_core e.zero_core
    d.core_subset e.core_subset d.core_dense e.core_dense d.tube e.tube
  obtain ⟨_, _, _, _, hU, hC, _⟩ := hTube.choose_spec.choose_spec
  have hB : MDifferentiable (B₁).model (𝓡 2) (B₁).embedding :=
    fun y ↦ (contMDiff_roundDiscEquatorEndpointBrane y).mdifferentiableAt (by simp)
  exact graphDiscEndpointProductGeometry B₁ B₁ hB hB
    d.toGraphDiscRegularSection.toGraphDiscSection
    e.toGraphDiscRegularSection.toGraphDiscSection
    (graphConstantEquatorDiscEndpointGeometry hq a)
    (graphConstantEquatorDiscEndpointGeometry hq b)
    (graphConstantEquatorPairDiscMarkedSection hq a b).toGraphDiscRegularSection.toGraphDiscSection
    rfl HEq.rfl hU hC

/-- At any original inactive edge point, the same retained marked
section has actual intrinsic evaluation and full physical geometry. -/
theorem exists_graphConstantEquatorPairDiscEndpointSection (hq : 2 < q) (y : S₂) :
    ∃ d : GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) ((P).prod P) J₂ y.val S₂ 2,
      Nonempty (GraphDiscNativeEvaluation ((𝓡 1).prod (𝓡 1))
        (fun z : Circle × Circle ↦
          ((roundDiscSphereEquatorPoint z.1).val, (roundDiscSphereEquatorPoint z.2).val))
        d.U d.map d.linearization) ∧
      GraphDiscEndpointGeometry B₂ d.toGraphDiscRegularSection.toGraphDiscSection := by
  obtain ⟨a, ha⟩ := surjective_roundDiscSphereEquatorPoint ⟨y.val.1, y.property.1⟩
  obtain ⟨b, hb⟩ := surjective_roundDiscSphereEquatorPoint ⟨y.val.2, y.property.2⟩
  have hy : y.val = ((roundDiscSphereEquatorPoint a).val, (roundDiscSphereEquatorPoint b).val) :=
    Prod.ext (congrArg Subtype.val ha).symm (congrArg Subtype.val hb).symm
  rw [hy]
  exact ⟨graphConstantEquatorPairDiscMarkedSection hq a b,
    graphConstantEquatorPairDiscMarkedSection_nativeEvaluation hq a b,
    graphConstantEquatorPairDiscEndpointGeometry hq a b⟩

end JainFirst.NativeInterface.V2
