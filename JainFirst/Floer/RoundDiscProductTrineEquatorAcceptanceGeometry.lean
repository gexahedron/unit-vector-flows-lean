module

public import JainFirst.Floer.RoundDiscProductTrineEquatorMarkedLift
public import JainFirst.Floer.RoundDiscProductTrineEquatorClassEvaluation
public import JainFirst.Floer.RoundDiscProductTrineEquatorBrane
import all JainFirst.Floer.RoundDiscProductTrineEquatorMarkedLift
import all JainFirst.Floer.RoundDiscProductTrineEquatorClassEvaluation
import all JainFirst.Floer.RoundTrineDiscOffShellChart
import all JainFirst.Floer.RoundTrineDiscNativeMarkedCoverage
import all JainFirst.Floer.RoundDiscProductTrineEquatorSection
import all JainFirst.Floer.RoundDiscProductEquatorNativeTube
import all JainFirst.Floer.RoundDiscProductConstantEquator
import all JainFirst.Floer.RoundDiscProductMarkedQuotient
import all JainFirst.Floer.Disc

/-! The exact geometric representatives and endpoints for the fixed trine
moving class in the genuine constant-equator product. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti Topology
open JainFirst.Floer JainFirst.PaperFaithful.Pearl2
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 2450000
set_option synthInstance.maxHeartbeats 120000

local notation "Jₑ" => TiltedTorus.sphereStructure
local notation "Jₚ" => discProductStructure triangleProductStructure Jₑ
local notation "Lₚ" => Set.prod triangle roundDiscSphereEquator
local notation "C(" a ")" => roundDiscSphereEquatorPoint a
local notation "B(" i "," a ")" => roundDiscProductConstantClass C(a) (trineDiagonalBasis i)

@[expose] def roundTrineEquatorEndpointRepresentative (i : Fin 3)
    (g : TriangleRotationGroup) (a : Circle) : MarkedDisc Jₚ 1 B(i,a) :=
  roundDiscMarkedConstantProduct triangleProductStructure Jₑ C(a) (trineDiagonalBasis i)
    (triangleRotatedReference i g) C(a)

@[expose] def roundTrineEquatorEndpointPoint (i : Fin 3) (g : TriangleRotationGroup)
    (a : Circle) : Lₚ :=
  ⟨((roundTrineReferenceEvaluation i g).val, C(a).val),
   (roundTrineReferenceEvaluation i g).property, C(a).property⟩

theorem roundTrineEquatorEndpointRepresentative_mark (i : Fin 3)
    (g : TriangleRotationGroup) (a : Circle) :
    ((roundTrineEquatorEndpointRepresentative i g a).mark 0 : ℂ) = 1 :=
  triangleRotatedReference_mark i g

theorem roundTrineEquatorEndpointRepresentative_eval (i : Fin 3)
    (g : TriangleRotationGroup) (a : Circle) :
    DiscModuli.eval 0 (Quotient.mk _ (roundTrineEquatorEndpointRepresentative i g a)) =
      roundTrineEquatorEndpointPoint i g a :=
  Subtype.ext (Prod.ext rfl rfl)

theorem roundTrineEquatorEndpointClass_eval_injective (i : Fin 3) (a : Circle) :
    Injective (DiscModuli.eval (J := Jₚ) (k := 1) (B := B(i,a)) 0) := by
  intro u v h
  let G := roundTrineEquatorClassEvaluationHomeomorph i a
  apply G.injective
  have huv := (roundTrineEquatorClassEvaluationHomeomorph_apply i a u).trans
    ((congrArg Subtype.val h).trans (roundTrineEquatorClassEvaluationHomeomorph_apply i a v).symm)
  exact Prod.ext (Subtype.ext (congrArg Prod.fst huv)) (Subtype.ext (congrArg Prod.snd huv))

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

/-- At the same chosen physical tube center, the whole map is the original
normalized product representative, including its values off the boundary. -/
theorem roundTrineEquatorEndpoint_map_zero (hq : 2 < q) (i : Fin 3)
    (g : TriangleRotationGroup) (a : Circle) (d : RoundTrineDiscOffShellChart hq i g) :
    roundDiscProductMap d.map (roundDiscEquatorNativeMap hq a) 0 =
      (roundTrineEquatorEndpointRepresentative i g a).map.val.toFun := by
  let E := roundDiscProductDomainEquiv (p := (q : ℝ≥0∞))
    (roundTrineAmbientPlanes i) roundDiscEquatorNativePlanes
  funext z
  change (d.map (E 0).1 z, roundDiscEquatorNativeMap hq a (E 0).2 z) = _
  rw [E.map_zero]
  change (d.map 0 z, roundDiscEquatorNativeMap hq a 0 z) =
    ((triangleRotatedReference i g).map.val z, C(a).val)
  rw [roundDiscEquatorNativeMap_zero, d.map_zero]
  exact Prod.ext (triangleRotatedReference_apply i g z).symm rfl

/-- At any actual brane evaluation point, one can choose the literal rotation
and constant factor while retaining exactly the original integral class label. -/
theorem exists_roundTrineEquatorEndpoint_rotation (i : Fin 3) (a₀ : Circle) (p : Lₚ) :
    ∃ (g : TriangleRotationGroup) (a : Circle),
      B(i,a₀) = B(i,a) ∧ p = roundTrineEquatorEndpointPoint i g a := by
  let p₁ : triangle := ⟨p.val.1, p.property.1⟩
  let p₂ : roundDiscSphereEquator := ⟨p.val.2, p.property.2⟩
  obtain ⟨a, ha⟩ := surjective_roundDiscSphereEquatorPoint p₂
  let g := trineEvaluationRotation i p₁
  have hg : roundTrineReferenceEvaluation i g = p₁ := triangleClassMarkedSection_eval i p₁
  refine ⟨g, a, roundDiscProductConstantClass_eq_of_path
    (PathConnectedSpace.somePath C(a₀) C(a)) _, ?_⟩
  exact Subtype.ext (Prod.ext (congrArg Subtype.val hg).symm (congrArg Subtype.val ha).symm)

end JainFirst.NativeInterface.V2
