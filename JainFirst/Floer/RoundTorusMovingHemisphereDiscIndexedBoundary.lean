module

public import JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFrame
public import JainFirst.Floer.RoundDiscProductEquatorBoundaryFrame
import all Mathlib.Analysis.Complex.Circle
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscIndexedFrame
import all JainFirst.Floer.RoundTorusMovingHemisphereDiscLowerGeometry
import all JainFirst.Floer.RoundDiscProductEquatorPhysical
import all JainFirst.Floer.RoundDiscProductEquatorCircleTangent

/-! Literal tangent of the actual original lower brane along all closed
boundary points in the same indexed displaced coordinate frame. -/

public noncomputable section

open Complex Function Manifold MeasureTheory Metric Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.DiscSobolev
open scoped ContDiff ENNReal NNReal Manifold Topology

namespace JainFirst.NativeInterface.V2

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3650000
set_option synthInstance.maxHeartbeats 150000

open JainFirst.Native.Slice.Block

variable {q : ℝ≥0} [Fact (1 ≤ (q : ℝ≥0∞))]

local notation "F" => EuclideanSpace ℝ (Fin 2)
local notation "E" => (Fin 3 → F)
local notation "L" => roundDiscEquatorModelLinear
local notation "Iπ" => sphereProductModel (Fin 3)
local notation "X" => (Fin 3 → UnitSphere)
local notation "U" => RoundTorusMovingHemisphereDiscIndexedGraph (q := q)
local notation "G" => roundTorusMovingHemisphereDiscIndexedDomainEquiv (q := q)
local notation "P" => roundTorusMovingHemisphereDiscNativePlanes
local notation "Q" => roundDiscEquatorNativePlanes
local notation "B" => lowerBrane (0 : ℝ)
local notation "m" => roundTorusMovingHemisphereDiscNativeMap
local notation "c" => roundDiscEquatorNativeMap
local notation "fm" => roundTorusMovingHemisphereDiscNativeFrame
local notation "fc" => roundDiscEquatorNativeFrame
local notation "u" => roundTorusMovingHemisphereDiscIndexedMap

private theorem roundTorusMovingHemisphereDiscConstantBoundary (hq : 2 < q) (a : Circle)
    {x : RoundDiscEquatorNativeGraph (q := q)} (hx : x ∈ roundDiscEquatorNativeRegion hq)
    (w : Circle) :
    ∃ b : Circle, c hq a x w = (roundDiscSphereEquatorPoint b).val ∧
      ∀ v : TangentSpace (𝓡 2) (c hq a x w),
        fc hq a x w v ∈ Q w ↔
          v ∈ (mfderiv (𝓡 1) (𝓡 2) (fun z : Circle ↦ (roundDiscSphereEquatorPoint z).val) b).range := by
  let r := (L (roundDiscEquatorNativeValue hq x (circleInclusion w))).re
  refine ⟨roundDiscEquatorCircleCurve a r, ?_, ?_⟩
  · exact (roundDiscEquatorNativeMap_real_boundary hq a x w).trans (roundDiscEquatorCircleCurve_embed a r).symm
  · intro v
    rw [← roundDiscEquatorRealPoint_tangent_range a r]
    exact roundDiscEquatorNativeFrame_boundary hq a hx w v

/-- Exact, indexed brane tangent equivalence for every represented physical
boundary point, including both actual constant factors. -/
theorem roundTorusMovingHemisphereDiscIndexedFrame_boundary (hq : 2 < q) (a : Fin 3 → Circle)
    {x : U} (hx : x ∈ roundTorusMovingHemisphereDiscIndexedAmbientRegion hq) (w : Circle)
    (v : TangentSpace Iπ (u hq a x w)) :
    roundTorusMovingHemisphereDiscIndexedFrame hq a x w v ∈ roundTorusMovingHemisphereDiscIndexedPlanes w ↔
      (B).TangentAt (u hq a x w) v := by
  obtain ⟨r, hr, h₀⟩ := roundTorusMovingHemisphereDiscNativeFrame_boundary hq (a 0) hx.1 w
  obtain ⟨b₁, hb₁, h₁⟩ := roundTorusMovingHemisphereDiscConstantBoundary hq (a 1) hx.2.1 w
  obtain ⟨b₂, hb₂, h₂⟩ := roundTorusMovingHemisphereDiscConstantBoundary hq (a 2) hx.2.2 w
  let b₀ := roundDiscEquatorCircleCurve (a 0 * w) (r / 2)
  let b : Fin 3 → Circle := ![b₀, b₁, b₂]
  have hb : (B).embedding b = u hq a x w := by
    funext j
    rw [roundTorusMovingHemisphereDiscLower_embedding_apply, roundTorusMovingHemisphereDiscIndexedMap_apply]
    fin_cases j
    · exact hr.symm
    · exact hb₁.symm
    · exact hb₂.symm
  have he : (B).TangentAt ((B).embedding b) (v : E) ↔ (B).TangentAt (u hq a x w) v :=
    Iff.of_eq (congrArg (fun p : X ↦ (B).TangentAt p ((tangentSpaceCastModel Iπ p).symm (v : E))) hb)
  rw [← he, roundTorusMovingHemisphereDiscLower_tangent,
    mem_roundTorusMovingHemisphereDiscIndexedPlanes, roundTorusMovingHemisphereDiscIndexedFrame_apply]
  constructor
  · rintro ⟨e₀, e₁, e₂⟩ i
    fin_cases i
    · exact (h₀ (v 0)).1 e₀
    · exact (h₁ (v 1)).1 e₁
    · exact (h₂ (v 2)).1 e₂
  · intro h
    exact ⟨(h₀ (v 0)).2 (h 0), (h₁ (v 1)).2 (h 1), (h₂ (v 2)).2 (h 2)⟩

end JainFirst.NativeInterface.V2
