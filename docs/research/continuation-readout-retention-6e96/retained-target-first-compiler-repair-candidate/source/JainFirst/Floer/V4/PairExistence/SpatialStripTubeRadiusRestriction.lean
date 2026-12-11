module

public import JainFirst.Floer.V4.PairExistence.SpatialStripLinearizationCongr
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.StationaryStripTube
import all JainFirst.Floer.V4.PairExistence.StripTubeValueReader

/-!
# Restrict an original spatial tube without changing its central operator

Only the admissible radius is reduced. The original value reader, physical
tube, compactified tube, fibre derivative and trace planes are retained.
On the smaller region the compactified maps and frames are the originals.
The central completed linearization is equal as a continuous linear map,
not merely conjugate. This does not identify independently chosen tubes.
This isolated research source has not been compiled.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Floer JainFirst.Analysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

local instance radiusRestrictionFactFour : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- Restrict only the radius of the supplied physical tube. -/
def withSmallerRadius (T : SpatialStripTube I (M := M) δ planes)
    (r : ℝ) (hr : 0 < r) (hrT : r ≤ T.radius) :
    SpatialStripTube I (M := M) δ planes where
  value := T.value
  value_smooth := T.value_smooth
  radius := r
  radius_pos := hr
  tube := T.tube
  compactTube := T.compactTube
  compactTube_continuous :=
    T.compactTube_continuous.mono (prod_mono le_rfl (ball_subset_ball hrT))
  compactTube_pullback := T.compactTube_pullback
  tube_smooth := T.tube_smooth.mono (prod_mono le_rfl (ball_subset_ball hrT))
  tube_injective w := (T.tube_injective w).mono (ball_subset_ball hrT)
  tube_frame w v hv := T.tube_frame w v (ball_subset_ball hrT hv)
  tube_frame_symm w v hv a := T.tube_frame_symm w v (ball_subset_ball hrT hv) a

variable (T : SpatialStripTube I (M := M) δ planes)
  (r : ℝ) (hr : 0 < r) (hrT : r ≤ T.radius)

/-- The smaller region is a literal ball for the original value reader. -/
theorem withSmallerRadius_region :
    (T.withSmallerRadius r hr hrT).region = {b | ‖T.value b‖ < r} := by
  simp only [region, StripValueTube.region, valueTube, withSmallerRadius]

theorem withSmallerRadius_region_subset :
    (T.withSmallerRadius r hr hrT).region ⊆ T.region := by
  intro b hb
  exact lt_of_lt_of_le hb hrT

theorem withSmallerRadius_core_subset :
    (T.withSmallerRadius r hr hrT).core ⊆ T.core := by
  intro b hb
  exact ⟨T.withSmallerRadius_region_subset r hr hrT hb.1, hb.2⟩

/-- The full original compactified map is retained on the smaller region. -/
theorem withSmallerRadius_map_eq {b : StripW1p δ planes 4}
    (hb : b ∈ (T.withSmallerRadius r hr hrT).region) :
    (T.withSmallerRadius r hr hrT).map b = T.map b := by
  have hb' : ‖T.value b‖ < r := hb
  have hbT : ‖T.value b‖ < T.radius := hb'.trans_le hrT
  ext q
  change T.compactTube
      (q, (if ‖T.value b‖ < r then
        (exists_stripValueCompactification (T.value b)).choose else 0) q) =
    T.compactTube
      (q, (if ‖T.value b‖ < T.radius then
        (exists_stripValueCompactification (T.value b)).choose else 0) q)
  rw [ite_eq_left hb', ite_eq_left hbT]

/-- At every point of the closed strip the model-linear frames coincide. -/
theorem withSmallerRadius_frame_eq {b : StripW1p δ planes 4}
    (hb : b ∈ (T.withSmallerRadius r hr hrT).region)
    {z : ℝ × ℝ} (hz : z ∈ Floer.closedStrip) :
    ((T.withSmallerRadius r hr hrT).frame b z : E ≃L[ℝ] E) =
      (T.frame b z : E ≃L[ℝ] E) := by
  rw [(T.withSmallerRadius r hr hrT).frame_eq_tubeFrame hb hz,
    T.frame_eq_tubeFrame (T.withSmallerRadius_region_subset r hr hrT hb) hz]
  rfl

/-- Shrinking the region does not alter the full raw-jet value reader. -/
theorem withSmallerRadius_fullBoundedValue :
    (T.withSmallerRadius r hr hrT).fullBoundedValue = T.fullBoundedValue := rfl

variable [ProperSpace E]
  {Z : Type} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]

/-- The exact original completed derivative survives the radius restriction. -/
theorem withSmallerRadius_spatialLinearization
    (background : (ℝ × ℝ) →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
    (hbackground : background ∈ boundedCompositionDomain U) :
    (T.withSmallerRadius r hr hrT).spatialLinearization background U hU G F
      (hG.mono (prod_mono le_rfl (ball_subset_ball hrT)))
      (hF.mono (prod_mono le_rfl (ball_subset_ball hrT))) =
      T.spatialLinearization background U hU G F hG hF := by
  exact (T.withSmallerRadius r hr hrT).spatialLinearization_eq_of_background_ae
    T background background U U hU hU G F
    (hG.mono (prod_mono le_rfl (ball_subset_ball hrT)))
    (hF.mono (prod_mono le_rfl (ball_subset_ball hrT))) hG hF
    hbackground hbackground (Filter.Eventually.of_forall (fun _ ↦ rfl))

end JainFirst.NativeInterface.V2.SpatialStripTube
