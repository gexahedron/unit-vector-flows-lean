module

public import JainFirst.Analysis.BoundedOpenComposition
import all Mathlib.Topology.ContinuousMap.Bounded.Normed

/-!
# Background features and genuine fibre coordinates

A fixed bounded background field and the actual continuous value reader
give the product feature field `(background z, value z)`. Its closed range
stays in the coefficient domain throughout the original value-reader ball.
-/

@[expose] public noncomputable section

open Metric Set
open scoped BoundedContinuousFunction

namespace JainFirst.Analysis

variable {α Z V X : Type*} [TopologicalSpace α]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- Fixed finite-dimensional background features with zero fibre displacement. -/
def fiberFeatureBackground (background : α →ᵇ Z) : α →ᵇ (Z × V) :=
  (ContinuousLinearMap.inl ℝ Z V).compLeftContinuousBounded α background

/-- The actual value reader placed in the displacement factor. -/
def fiberFeatureReader (R : X →L[ℝ] BoundedContinuousFunction α V) :
    X →L[ℝ] BoundedContinuousFunction α (Z × V) :=
  ((ContinuousLinearMap.inr ℝ Z V).compLeftContinuousBounded α).comp R

@[simp]
theorem fiberFeatureBackground_apply (background : α →ᵇ Z) (z : α) :
    fiberFeatureBackground (V := V) background z = (background z, 0) := rfl

@[simp]
theorem fiberFeatureReader_apply (R : X →L[ℝ] BoundedContinuousFunction α V)
    (x : X) (z : α) : fiberFeatureReader (Z := Z) R x z = (0, R x z) := rfl

@[simp]
theorem fiberFeatures_apply (background : α →ᵇ Z)
    (R : X →L[ℝ] BoundedContinuousFunction α V) (x : X) (z : α) :
    (fiberFeatureBackground (V := V) background + fiberFeatureReader (Z := Z) R x) z =
      (background z, R x z) := by
  change (background z, (0 : V)) + (0, R x z) = _
  simp only [Prod.mk_add_mk, add_zero, zero_add]

/-- The original reader ball lies in the actual closed-range admissible set. -/
theorem fiberFeatures_mem_domain (background : α →ᵇ Z)
    (R : X →L[ℝ] BoundedContinuousFunction α V) {U : Set Z} {r : ℝ}
    (hb : background ∈ boundedCompositionDomain U) {x : X} (hx : ‖R x‖ < r) :
    fiberFeatureBackground (V := V) background + fiberFeatureReader (Z := Z) R x ∈
      boundedCompositionDomain (U ×ˢ ball (0 : V) r) := by
  have hrange : range ((fiberFeatureBackground (V := V) background +
      fiberFeatureReader (Z := Z) R x : α →ᵇ (Z × V)) : α → Z × V) ⊆
      closure (range background) ×ˢ closedBall (0 : V) ‖R x‖ := by
    rintro y ⟨z, rfl⟩
    rw [fiberFeatures_apply]
    exact ⟨subset_closure (mem_range_self z), mem_closedBall_zero_iff.mpr ((R x).norm_coe_le_norm z)⟩
  have hclosed : IsClosed (closure (range background) ×ˢ closedBall (0 : V) ‖R x‖) :=
    isClosed_closure.prod isClosed_closedBall
  exact (closure_minimal hrange hclosed).trans fun y hy ↦
    ⟨hb hy.1, mem_ball_zero_iff.mpr ((mem_closedBall_zero_iff.mp hy.2).trans_lt hx)⟩

/-- The zero displacement has exactly the original admissible background range. -/
theorem fiberFeatureBackground_mem_domain (background : α →ᵇ Z) {U : Set Z} {r : ℝ}
    (hb : background ∈ boundedCompositionDomain U) (hr : 0 < r) :
    fiberFeatureBackground (V := V) background ∈ boundedCompositionDomain (U ×ˢ ball 0 r) := by
  have h := fiberFeatures_mem_domain background
    (0 : V →L[ℝ] BoundedContinuousFunction α V) hb (x := 0) (by simpa using hr)
  simpa only [map_zero, add_zero] using h

end JainFirst.Analysis
