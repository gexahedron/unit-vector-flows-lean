module

public import JainFirst.Floer.GraphDiscEndpointGeometry
public import JainFirst.Floer.GraphHemisphereDiscEndpointReciprocal
public import JainFirst.Floer.GraphActiveHemisphereIntrinsicEvaluation
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscBoundaryFrame
public import JainFirst.Floer.RoundTorusMovingHemisphereDiscNativeVariation
public import JainFirst.Floer.RoundDiscHamiltonianTransportStateAtBase
import all JainFirst.Floer.GraphDiscEndpointGeometry
import all JainFirst.Floer.GraphActiveDiscPhysicalOrbit
import all JainFirst.Floer.GraphActiveDiscSlicedSection
import all JainFirst.Floer.GraphActiveDiscRegularity
import all JainFirst.Floer.GraphCliffordDiscSection
import all JainFirst.Floer.GraphCliffordDiscTube
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscFrameRead
import all JainFirst.Floer.RoundDiscHamiltonianTransportTube

/-!
# Physical endpoint geometry for the two retained hemisphere sections

Both clauses of the hemisphere choice retain the original graph factor's
map and frame. The inner case uses the exact native moving-disc frame.
The outer case uses its already selected inverse reciprocal differential,
with tangent transport, the state chain rule and the same norm constant.
-/

public noncomputable section

open Complex Function Manifold MeasureTheory Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4
open scoped ContDiff ENNReal Manifold NNReal Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000
set_option synthInstance.maxHeartbeats 150000

local instance graphHemisphereDiscEndpointGeometrySubmoduleNormedSpace
    {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (S : Submodule ℝ X) : NormedSpace ℝ S :=
  SubmoduleClass.toNormedSpace (𝕜 := ℝ) (R := ℝ) S

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "W" => RoundTorusMovingHemisphereDiscNativeGraph (q := q)
local notation "P" => roundTorusMovingHemisphereDiscNativePlanes
local notation "B" => roundDiscEquatorEndpointBrane
local notation "m" => roundTorusMovingHemisphereDiscNativeMap
local notation "fr" => roundTorusMovingHemisphereDiscNativeFrame
local notation "rot" => TiltedTorus.sphereRotation roundTorusMovingHemisphereDiscReciprocalRotation

/-- The native moving boundary plane is precisely the tangent of the
original circle brane at its actual lifted physical boundary point. -/
theorem graphHemisphereEndpointNative_boundary (hq : 2 < q) (a : Circle)
    {x : W} (hx : x ∈ roundTorusMovingHemisphereDiscNativeRegion hq)
    (w : ℂ) (hw : w ∈ discBoundary) (v : TangentSpace (𝓡 2) (m hq a x w)) :
    fr hq a x w v ∈ P w ↔ (B).TangentAt (m hq a x w) v := by
  let w' : Circle := ⟨w, hw⟩
  obtain ⟨r, hm, hf⟩ := roundTorusMovingHemisphereDiscNativeFrame_boundary hq a hx w'
  have hpoint : (B).TangentAt
      (roundDiscSphereEquatorPoint (roundDiscEquatorCircleCurve (a * w') (r / 2))).val v =
        (B).TangentAt (m hq a x w) v :=
    congrArg (fun z : UnitSphere ↦ (B).TangentAt z (v : F)) hm.symm
  exact (hf v).trans ((roundDiscEquatorEndpointBrane_tangentAt
    (roundDiscEquatorCircleCurve (a * w') (r / 2)) v).trans (Iff.of_eq hpoint))

/-- The original canonical active factor already has all three physical
endpoint clauses. No hypothetical frame bounds or tangent identification
are needed for either hemisphere or any boundary phase. -/
theorem graphCliffordActiveEndpointGeometry (hq : 2 < q) (k : Bool) (a : Circle) :
    GraphDiscEndpointGeometry B (graphCliffordFactorSection hq k a true) := by
  cases k
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx w hw v
      have hU : x ∈ roundTorusMovingHemisphereDiscNativeRegion hq :=
        (graphCliffordFactorSection hq false a true).core_subset hx
      exact graphHemisphereEndpointNative_boundary hq a hU w hw v
    · intro x hx ξ v hξ hv z hz
      have hU : x ∈ roundTorusMovingHemisphereDiscNativeRegion hq :=
        (graphCliffordFactorSection hq false a true).core_subset hx
      exact roundTorusMovingHemisphereDiscNativeVariation hq a hU v hξ hv ⟨z, hz⟩
    · exact exists_roundTorusMovingHemisphereDiscNativeFrame_bounds hq a
  · refine ⟨?_, ?_, ?_⟩
    · intro x hx w hw v
      have hU : x ∈ roundTorusMovingHemisphereDiscNativeRegion hq :=
        (graphCliffordFactorSection hq true a true).core_subset hx
      exact graphHemisphereEndpointReciprocal_frame_tangent
        (m hq a⁻¹ x w) (fr hq a⁻¹ x w) (P w)
        (fun v ↦ graphHemisphereEndpointNative_boundary hq a⁻¹ hU w hw v) v
    · intro x hx ξ v hξ hv z hz
      have hU : x ∈ roundTorusMovingHemisphereDiscNativeRegion hq :=
        (graphCliffordFactorSection hq true a true).core_subset hx
      have h := roundTorusMovingHemisphereDiscNativeVariation hq a⁻¹ hU v hξ hv ⟨z, hz⟩
      exact roundDiscHamiltonianTransport_variation_at_base
        (f := fun t : ℝ ↦ m hq a⁻¹ (x + t • v) z) (x := m hq a⁻¹ x z) rot (by simp)
        (fr hq a⁻¹ x z) (ξ z) h
    · obtain ⟨C, hC, hbound⟩ := exists_roundTorusMovingHemisphereDiscNativeFrame_bounds hq a⁻¹
      refine ⟨C, hC, fun x hx z hz v ↦ ?_⟩
      exact graphHemisphereEndpointReciprocal_frame_bounds
        (m hq a⁻¹ x z) (fr hq a⁻¹ x z) C (hbound x hx z hz) v

/-- Adding the actual source normalization and physical conformal orbit
does not change the retained map, frame, core or physical geometry. -/
theorem graphCliffordActivePhysicalSlicedEndpointGeometry (hq : 2 < q) (k : Bool) (a : Circle) :
    GraphDiscEndpointGeometry B
      (graphCliffordActivePhysicalSlicedSection hq k a).toGraphDiscSection :=
  graphCliffordActiveEndpointGeometry hq k a

/-- The intrinsic evaluation and endpoint geometry refer literally to
the same normalized hemisphere section used by the active edge product. -/
theorem graphCliffordActiveIntrinsicEndpointGeometry (hq : 2 < q) (k : Bool) (a : Circle) :
    let d := graphCliffordActivePhysicalSlicedSection hq k a
    GraphDiscEndpointGeometry B d.toGraphDiscSection ∧
      Nonempty (GraphDiscNativeEvaluation (X := d.normalization.slice.ker) (𝓡 1)
        (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val)
        (Subtype.val ⁻¹' d.U) (fun x z ↦ d.map x.val z)
        (d.linearization.comp d.normalization.slice.ker.subtypeL)) :=
  ⟨graphCliffordActivePhysicalSlicedEndpointGeometry hq k a,
    ⟨graphCliffordActiveNativeEvaluation hq k a⟩⟩

end JainFirst.NativeInterface.V2
