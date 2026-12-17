module

public import JainFirst.Floer.V4.PairExistence.SpatialStripTube
public import JainFirst.Analysis.FiberFeatureFields
public import JainFirst.Analysis.LocalHadamardFactor
public import JainFirst.Native.StripSpatialSection
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.Strip
import all JainFirst.NativeInterface.V2.Strips

/-!
# Nonlinear sections of actual spatial strip tubes

The section uses the tube's own unweighted coordinate reader. Compact
background features and a smooth local geometric residual determine the
coefficient fields on its original open ball. Hadamard factorization turns
the residual into an Lp multiplier without requiring it to vanish away from
the actual central strip.
-/

@[expose] public noncomputable section

open Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold BoundedContinuousFunction

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Analysis JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 500000

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "W" => StripW1p δ planes 4
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

variable (T : SpatialStripTube I (M := M) δ planes)
  (background : BoundedContinuousFunction Point Z) (U : Set Z)

omit [ProperSpace E] [ProperSpace Z] in
/-- No extra Sobolev-domain premise is needed: the tube's own coordinate ball
already gives the genuine open product coefficient domain. -/
theorem spatialFeatures_mem_domain (hbackground : background ∈ boundedCompositionDomain U)
    {b : W} (hb : b ∈ T.region) :
    fiberFeatureBackground (V := E) background + fiberFeatureReader (Z := Z) T.fullBoundedValue b ∈
      boundedCompositionDomain (U ×ˢ ball (0 : E) T.radius) := by
  apply fiberFeatures_mem_domain background T.fullBoundedValue hbackground
  rw [T.norm_fullBoundedValue]
  exact hb

variable (hU : IsOpen U) (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
  (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
  (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))

omit [ProperSpace E] [ProperSpace Z] in
include hU hF in
/-- The actual local zeroth-order residual has a smooth displacement coefficient. -/
theorem spatialHadamard_smooth :
    ContDiffOn ℝ ∞ (fiberHadamardFactor F) (U ×ˢ ball 0 T.radius) :=
  contDiffOn_fiberHadamardFactor hU isOpen_ball (convex_ball (0 : E) T.radius)
    (mem_ball_self T.radius_pos) hF

/-- The completed nonlinear equation on the tube's original native carrier. -/
def spatialSection : W → StripLp (E := E) 4 :=
  stripSpatialSection δ planes 4 (fiberFeatureBackground (V := E) background)
    (fiberFeatureReader (Z := Z) T.fullBoundedValue) G (fiberHadamardFactor F)
    (U ×ˢ ball 0 T.radius) hG.continuousOn (T.spatialHadamard_smooth U hU F hF).continuousOn

@[simp]
theorem spatialSection_zero : T.spatialSection background U hU G F hG hF 0 = 0 :=
  stripSpatialSection_zero δ planes 4 (fiberFeatureBackground (V := E) background)
    (fiberFeatureReader (Z := Z) T.fullBoundedValue) G (fiberHadamardFactor F)
    (U ×ˢ ball 0 T.radius) hG.continuousOn (T.spatialHadamard_smooth U hU F hF).continuousOn

/-- All orders of smoothness on the actual full-state chart region. -/
theorem spatialSection_smooth (hbackground : background ∈ boundedCompositionDomain U) :
    ContDiffOn ℝ ∞ (T.spatialSection background U hU G F hG hF) T.region := by
  unfold spatialSection
  exact (contDiffOn_stripSpatialSection (V := E) (Z := Z × E)
    (G := G) (B := fiberHadamardFactor F) (U := U ×ˢ ball 0 T.radius) δ planes 4 (fiberFeatureBackground (V := E) background)
    (fiberFeatureReader (Z := Z) T.fullBoundedValue) (hU.prod isOpen_ball) hG
    (T.spatialHadamard_smooth U hU F hF)).mono
      (fun _ hb ↦ T.spatialFeatures_mem_domain background U hbackground hb)

/-- The literal variable native jet operator at the central strip. -/
def spatialLinearization : W →L[ℝ] StripLp (E := E) 4 :=
  stripSpatialLinearization δ planes 4 (fiberFeatureBackground (V := E) background) G (fiberHadamardFactor F)
    (U ×ˢ ball 0 T.radius) hG.continuousOn (T.spatialHadamard_smooth U hU F hF).continuousOn

/-- This derivative is computed from the nonlinear section, not supplied as data. -/
theorem spatialSection_hasFDerivAt_zero (hbackground : background ∈ boundedCompositionDomain U) :
    HasFDerivAt (T.spatialSection background U hU G F hG hF)
      (T.spatialLinearization background U hU G F hG hF) 0 := by
  unfold spatialSection spatialLinearization
  exact hasFDerivAt_stripSpatialSection_zero (V := E) (Z := Z × E)
    (G := G) (B := fiberHadamardFactor F) (U := U ×ˢ ball 0 T.radius) δ planes 4 (fiberFeatureBackground (V := E) background)
    (fiberFeatureReader (Z := Z) T.fullBoundedValue) (hU.prod isOpen_ball)
    (fiberFeatureBackground_mem_domain background hbackground T.radius_pos) hG
    (T.spatialHadamard_smooth U hU F hF)

/-- The exact coefficient matrix consists of the actual background principal
matrix and the partial derivative of the actual zeroth-order residual. -/
theorem spatialLinearization_ae (hbackground : background ∈ boundedCompositionDomain U) (b : W) :
    T.spatialLinearization background U hU G F hG hF b =ᵐ[ν] fun z ↦
      (b.val z).2.1 + G (background z, 0) (b.val z).2.2 +
        fderiv ℝ (fun q : E ↦ F (background z, q)) 0 (b.val z).1 := by
  unfold spatialLinearization
  have h := stripSpatialLinearization_ae δ planes 4 (fiberFeatureBackground (V := E) background)
    G (fiberHadamardFactor F) (U ×ˢ ball 0 T.radius) hG.continuousOn
    (T.spatialHadamard_smooth U hU F hF).continuousOn
    (fiberFeatureBackground_mem_domain background hbackground T.radius_pos) b
  filter_upwards [h] with z hz
  simpa only [fiberFeatureBackground_apply, fiberHadamardFactor_zero] using hz

/-- On the smooth core, the section is precisely the weighted spatial geometric
formula. Vanishing is required only along the actual reference solution. -/
theorem spatialSection_smoothCore (hbackground : background ∈ boundedCompositionDomain U)
    (hzero : ∀ z ∈ closedStrip, F (background z, 0) = 0)
    (ξ : Point → E) (b : W) (hb : b ∈ T.region)
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hjet : (b.val : Point → E × E × E) =ᵐ[ν] stripJet δ ξ) :
    T.spatialSection background U hU G F hG hF b =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) •
        (fderivWithin ℝ ξ closedStrip z (1, 0) +
          G (background z, ξ z) (fderivWithin ℝ ξ closedStrip z (0, 1)) + F (background z, ξ z)) := by
  unfold spatialSection
  have h := stripSpatialSection_smoothCore δ planes 4 (fiberFeatureBackground (V := E) background)
    (fiberFeatureReader (Z := Z) T.fullBoundedValue) G (fiberHadamardFactor F)
    (U ×ˢ ball 0 T.radius) hG.continuousOn (T.spatialHadamard_smooth U hU F hF).continuousOn
    ξ b (T.spatialFeatures_mem_domain background U hbackground hb) hjet
  have hopen : MeasurableSet openStrip := (isOpen_Ioo.preimage continuous_snd).measurableSet
  filter_upwards [h, ae_restrict_mem hopen] with z hz hmem
  have hclosed : z ∈ closedStrip := ⟨hmem.1.le, hmem.2.le⟩
  have hball : ξ z ∈ ball 0 T.radius :=
    T.value_smooth ξ b hξ hjet ⟨z, hclosed⟩ ▸ T.value_ball hb ⟨z, hclosed⟩
  have hfactor := eq_fiberHadamardFactor_apply isOpen_ball (convex_ball (0 : E) T.radius)
    (mem_ball_self T.radius_pos) hF (hbackground (subset_closure (mem_range_self z))) hball
    (hzero z hclosed)
  simp only [fiberFeatureBackground_apply, fiberFeatureReader_apply, Prod.mk_add_mk,
    add_zero, zero_add] at hz
  rw [T.fullBoundedValue_smooth ξ b hξ hjet hclosed, ← hfactor] at hz
  exact hz

end JainFirst.NativeInterface.V2.SpatialStripTube
