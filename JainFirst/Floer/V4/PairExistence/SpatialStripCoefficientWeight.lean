module

public import JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
public import JainFirst.Native.StripAnalysis.JetOperator
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Native.StripSpatialSection

/-! The actual spatial derivative has the same raw first-jet coefficient
at every weight on the same geometric centre. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Analysis JainFirst.Native JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Jet" => (E × E × E)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable (T : SpatialStripTube I (M := M) δ planes)
  (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
  (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
  (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
  (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))

/-- Use the bounded coefficient of the actual spatial derivative. -/
def spatialCentreJetCoefficient : Lp (Jet →L[ℝ] E) ∞ ν :=
  BoundedContinuousFunction.toLpTop ν ℝ
    (boundedOpenComposition (spatialJetCoefficient G (fiberHadamardFactor F)) (U ×ˢ ball 0 T.radius)
      (continuousOn_spatialJetCoefficient hG.continuousOn (T.spatialHadamard_smooth U hU F hF).continuousOn)
      (fiberFeatureBackground (V := E) background))

theorem spatialCentreJetCoefficient_ae (hbackground : background ∈ boundedCompositionDomain U) :
    ∀ᵐ z ∂ν, ∀ j : Jet,
      T.spatialCentreJetCoefficient background U hU G F hG hF z j =
        j.2.1 + G (background z,0) j.2.2 + fderiv ℝ (fun x : E ↦ F (background z,x)) 0 j.1 := by
  let g := boundedOpenComposition (spatialJetCoefficient G (fiberHadamardFactor F)) (U ×ˢ ball 0 T.radius)
    (continuousOn_spatialJetCoefficient hG.continuousOn (T.spatialHadamard_smooth U hU F hF).continuousOn)
    (fiberFeatureBackground (V := E) background)
  have hBg := fiberFeatureBackground_mem_domain (V := E) background hbackground T.radius_pos
  filter_upwards [BoundedContinuousFunction.coeFn_toLpTop ν (𝕜 := ℝ) g] with z hz j
  change (BoundedContinuousFunction.toLpTop ν ℝ g) z j = _
  rw [hz]
  have hg : g z = spatialJetCoefficient G (fiberHadamardFactor F) (background z,0) := by
    unfold g
    rw [boundedOpenComposition_apply _ _ _ hBg,fiberFeatureBackground_apply]
  rw [hg,spatialJetCoefficient_apply,fiberHadamardFactor_zero]

/-- This is literally the original L4 jet operator, with the same coefficient
acting on the same three completed raw slots. -/
theorem spatialLinearization_eq_centreJetOperator :
    T.spatialLinearization background U hU G F hG hF =
      StripAnalysis.stripJetOperator δ planes 4 (T.spatialCentreJetCoefficient background U hU G F hG hF) := by
  simp only [spatialLinearization,stripSpatialLinearization,spatialCentreJetCoefficient]

end JainFirst.NativeInterface.V2.SpatialStripTube
