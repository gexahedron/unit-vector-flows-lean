module

public import JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
public import JainFirst.Floer.V4.PairExistence.SpatialStripMapTopology
import all JainFirst.Analysis.FiberFeatureFields
import all JainFirst.Analysis.SpatialJetSection
import all JainFirst.Native.StripSpatialSection

/-!
# The actual section as a continuous-value dependent linear operator

The full state enters linearly through its original raw jet. Only the
bounded continuous value enters the nonlinear coefficient operator. This
separation allows a Fredholm estimate to control the topology of its zeros.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 600000

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "W" => StripW1p δ planes 4
local notation "Values" => (Point →ᵇ E)

variable (T : SpatialStripTube I (M := M) δ planes)

/-- The full continuous value reader still determines the actual native
state, including its weak derivative slots. -/
theorem fullBoundedValue_injective (hδ : 0 ≤ δ) : Injective T.fullBoundedValue := by
  intro b c h
  apply T.value_injective hδ
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  rw [← map_sub, ← T.norm_fullBoundedValue, map_sub, h, sub_self, norm_zero]

variable (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
  (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
  (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
  (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))

/-- Freeze only the actual continuous displacement in the nonlinear
coefficients, retaining the three original linear weighted jet readers. -/
def spatialValueOperator (ξ : Values) : W →L[ℝ] StripLp (E := E) 4 :=
  stripRawDs δ planes 4 +
    (openFeatureMultiplier G (U ×ˢ ball 0 T.radius) hG.continuousOn
      (fiberFeatureBackground (V := E) background +
        fiberFeatureReader (Z := Z) (ContinuousLinearMap.id ℝ Values) ξ)).comp (stripRawDt δ planes 4) +
    (openFeatureMultiplier (fiberHadamardFactor F) (U ×ˢ ball 0 T.radius)
      (T.spatialHadamard_smooth U hU F hF).continuousOn
      (fiberFeatureBackground (V := E) background +
        fiberFeatureReader (Z := Z) (ContinuousLinearMap.id ℝ Values) ξ)).comp (stripRawValue δ planes 4)

/-- This is an equality with the original completed section, on the whole
native state space, rather than a replacement equation. -/
theorem spatialSection_eq_spatialValueOperator (b : W) :
    T.spatialSection background U hU G F hG hF b =
      T.spatialValueOperator background U hU G F hG hF (T.fullBoundedValue b) b := by
  rfl

/-- The coefficient operator is smooth in the continuous-value norm on the
actual tube ball. No derivative of the value field occurs in this norm. -/
theorem contDiffOn_spatialValueOperator
    (hbackground : background ∈ boundedCompositionDomain U) :
    ContDiffOn ℝ ∞ (T.spatialValueOperator background U hU G F hG hF)
      (ball (0 : Values) T.radius) := by
  let R := fiberFeatureReader (Z := Z) (ContinuousLinearMap.id ℝ Values)
  let a : Values → Point →ᵇ (Z × E) := fun ξ ↦ fiberFeatureBackground (V := E) background + R ξ
  have ha : ContDiff ℝ ∞ a := contDiff_const.add R.contDiff
  have hm : MapsTo a (ball (0 : Values) T.radius)
      (boundedCompositionDomain (U ×ˢ ball (0 : E) T.radius)) := by
    intro ξ hξ
    exact fiberFeatures_mem_domain background (ContinuousLinearMap.id ℝ Values) hbackground
      (mem_ball_zero_iff.mp hξ)
  have hA := (contDiffOn_openFeatureMultiplier (p := (4 : ℝ≥0∞))
    (μ := volume.restrict Floer.openStrip) (hU.prod isOpen_ball) hG).comp ha.contDiffOn hm
  have hB := (contDiffOn_openFeatureMultiplier (p := (4 : ℝ≥0∞))
    (μ := volume.restrict Floer.openStrip) (hU.prod isOpen_ball)
      (T.spatialHadamard_smooth U hU F hF)).comp ha.contDiffOn hm
  exact (contDiffOn_const.add (hA.clm_comp contDiffOn_const)).add (hB.clm_comp contDiffOn_const)

/-- Its central value is the genuine derivative already used for native
Fredholm analysis. -/
theorem spatialValueOperator_zero
    (hbackground : background ∈ boundedCompositionDomain U) :
    T.spatialValueOperator background U hU G F hG hF 0 =
      T.spatialLinearization background U hU G F hG hF := by
  simpa only [spatialValueOperator, spatialLinearization, _root_.map_zero, add_zero] using
    (stripSpatialLinearization_eq_raw δ planes 4 (fiberFeatureBackground (V := E) background)
      G (fiberHadamardFactor F) (U ×ˢ ball (0 : E) T.radius) hG.continuousOn
      (T.spatialHadamard_smooth U hU F hF).continuousOn
      (fiberFeatureBackground_mem_domain background hbackground T.radius_pos)).symm

end JainFirst.NativeInterface.V2.SpatialStripTube
