module

public import JainFirst.Floer.GraphConstantDiscMarkedPair
public import JainFirst.Floer.GraphConstantDiscMarkedEquator
import all JainFirst.Floer.GraphConstantDiscMarkedPair
import all JainFirst.Floer.GraphConstantDiscMarkedEquator

/-! Actual constant equator-pair support charts for inactive unreplaced
graph edges. Both original sphere factors, tangent planes and nonlinear
sections remain attached to one marked constant-disc record. -/

public noncomputable section

open Function Manifold Set TauCeti
open JainFirst.Floer
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "P" => roundDiscEquatorNativePlanes 0
local notation "J₂" => discProductStructure TiltedTorus.sphereStructure TiltedTorus.sphereStructure
local notation "S₂" => ({y : UnitSphere × UnitSphere |
  y.1 ∈ roundDiscSphereEquator ∧ y.2 ∈ roundDiscSphereEquator})

/-- The literal original equator pair at any prescribed phases has its
same-section completed zero chart and actual constant kernel evaluation. -/
def graphConstantEquatorPairDiscMarkedSection (hq : 2 < q) (a b : Circle) :
    GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) ((P).prod P) J₂
      ((roundDiscSphereEquatorPoint a).val, (roundDiscSphereEquatorPoint b).val) S₂ 2 :=
  graphConstantDiscPairMarkedSection P P TiltedTorus.sphereStructure TiltedTorus.sphereStructure
    (roundDiscSphereEquatorPoint a).val (roundDiscSphereEquatorPoint b).val
    roundDiscSphereEquator roundDiscSphereEquator 1 1
    (graphConstantEquatorDiscMarkedSection hq a) (graphConstantEquatorDiscMarkedSection hq b)

/-- Every original point of an inactive equator-pair support has an
actual marked constant section, without supplying any analytic premise. -/
theorem exists_graphConstantEquatorPairDiscMarkedSection (hq : 2 < q) (y : S₂) :
    Nonempty (GraphConstantDiscMarkedSection (p := (q : ℝ≥0∞)) ((P).prod P) J₂ y.val S₂ 2) := by
  obtain ⟨d⟩ := exists_graphConstantEquatorDiscMarkedSection hq ⟨y.val.1, y.property.1⟩
  obtain ⟨e⟩ := exists_graphConstantEquatorDiscMarkedSection hq ⟨y.val.2, y.property.2⟩
  exact ⟨graphConstantDiscPairMarkedSection P P TiltedTorus.sphereStructure TiltedTorus.sphereStructure
    y.val.1 y.val.2 roundDiscSphereEquator roundDiscSphereEquator 1 1 d e⟩

end JainFirst.NativeInterface.V2
