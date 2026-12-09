module

public import JainFirst.Floer.V4.PairExistence.StationaryCoordinateResidual
public import JainFirst.Floer.V4.PairExistence.StripTubeValueReader
import all JainFirst.Floer.V4.PairExistence.StationaryStripTube
import all JainFirst.Floer.Strip
import all Mathlib.Geometry.Manifold.IsManifold.Basic

/-!
# The actual homogeneous residual in a stationary strip tube

A time-independent chart tube has the literal coordinate CR expression on its
smooth core. The frame and map are those of the completed tube, including the
closed-strip derivatives that occur in the raw weighted jet.
-/

public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.StripValueTube

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "W" => StripW1p δ planes 4

variable (T : StripValueTube I (M := M) δ planes)
  (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
  (hball : closedBall (0 : E) T.radius ⊆ ψ.target)
  (hT : ∀ q : ℝ × E, T.tube q = ψ.symm q.2)

include hball hT

omit [IsManifold I ∞ M] in
/-- Every actual tube value stays in the coordinate source. -/
theorem stationary_stripMap_mem {b : W} (hb : b ∈ T.region)
    {w : ℝ × ℝ} (hw : w ∈ closedStrip) : stripMap (T.map b) w ∈ ψ.source := by
  rw [T.stripMap_eq_tube hb hw, hT]
  exact ψ.toPartialEquiv.map_target (hball (ball_subset_closedBall (T.value_ball hb _)))

omit [IsManifold I ∞ M] in
/-- The chart reads the actual represented coordinate function on the entire
closed strip. -/
theorem stationary_stripMap_coords {b : W} (hb : b ∈ T.region)
    (ξ : ℝ × ℝ → E) (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hjet : (b.val : ℝ × ℝ → E × E × E) =ᵐ[volume.restrict openStrip] stripJet δ ξ) :
    EqOn (ψ ∘ stripMap (T.map b)) ξ closedStrip := by
  intro w hw
  change ψ (stripMap (T.map b) w) = ξ w
  rw [T.stripMap_eq_tube hb hw, hT]
  change ψ (ψ.symm (T.value b ⟨w, hw⟩)) = ξ w
  exact (ψ.right_inv (hball (ball_subset_closedBall (T.value_ball hb _)))).trans
    (T.value_smooth ξ b hξ hjet ⟨w, hw⟩)

variable
  (hF : ∀ τ : ℝ, ∀ (q : E) (hq : q ∈ ball (0 : E) T.radius),
    (T.tube_frame τ q hq : E ≃L[ℝ] E) =
      partialChartFrame ψ (ψ.symm q)
        (ψ.toPartialEquiv.map_target (hball (ball_subset_closedBall hq))))

include hF

omit [IsManifold I ∞ M] in
/-- The tube frame is the actual chart derivative at the actual map value. -/
theorem stationary_frame_eq {b : W} (hb : b ∈ T.region)
    {w : ℝ × ℝ} (hw : w ∈ closedStrip) :
    (T.frame b w : E ≃L[ℝ] E) =
      partialChartFrame ψ (stripMap (T.map b) w)
        (T.stationary_stripMap_mem ψ hball hT hb hw) := by
  have hpoint := (T.stripMap_eq_tube hb hw).trans (hT (w.2, T.value b ⟨w, hw⟩))
  have hframe := (T.frame_eq_tubeFrame hb hw).trans
    (hF w.2 (T.value b ⟨w, hw⟩) (T.value_ball hb _))
  have hcongr {x y : M} (hx : x ∈ ψ.source) (hy : y ∈ ψ.source) (hxy : x = y) :
      (partialChartFrame ψ x hx : E ≃L[ℝ] E) = partialChartFrame ψ y hy := by
    subst y
    rfl
  exact hframe.trans (hcongr _ _ hpoint.symm)

/-- Equality with the actual geometric homogeneous residual at every interior
point, retaining the boundary-aware derivatives of the represented function. -/
theorem stationary_frame_residual (J : SmoothAlmostComplexStructure I M)
    {b : W} (hb : b ∈ T.core) (ξ : ℝ × ℝ → E)
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hjet : (b.val : ℝ × ℝ → E × E × E) =ᵐ[volume.restrict openStrip] stripJet δ ξ)
    {w : ℝ × ℝ} (hw : w ∈ openStrip) :
    T.frame b w
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap (T.map b)) w (1, 0) +
        J.toEndomorphism (stripMap (T.map b) w)
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I (stripMap (T.map b)) w (0, 1))) =
      fderivWithin ℝ ξ closedStrip w (1, 0) +
        J.chartPushforward ψ.toOpenPartialHomeomorph (ξ w)
          (fderivWithin ℝ ξ closedStrip w (0, 1)) := by
  have hs : MapsTo (stripMap (T.map b)) closedStrip ψ.source :=
    fun _ hw ↦ T.stationary_stripMap_mem ψ hball hT hb.1 hw
  have hc := T.stationary_stripMap_coords ψ hball hT hb.1 ξ hξ hjet
  have h := partialChartFrame_stripResidual J ψ (stripMap (T.map b)) ξ
    (T.map_smooth_on_core hb) hs hc hw
  rw [← T.stationary_frame_eq ψ hball hT hF hb.1 ⟨hw.1.le, hw.2.le⟩] at h
  exact h

end JainFirst.NativeInterface.V2.StripValueTube
