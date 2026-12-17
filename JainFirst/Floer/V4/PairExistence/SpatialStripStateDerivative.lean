module

public import JainFirst.Native.StripSpatialDerivative
public import JainFirst.Analysis.HadamardDerivative
public import JainFirst.Floer.V4.PairExistence.SpatialStripWeakEquation
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-! The geometric derivative at a noncentral completed tube state. -/

public noncomputable section

open Manifold MeasureTheory Metric Set
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.StripGluing.Sobolev

set_option backward.isDefEq.respectTransparency false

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
  (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
  (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
  (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
  (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))

/-- Differentiating the actual completed section recovers the original
geometric coefficients at the represented state. The reference residual
need not vanish, and both derivative and value slots keep their weight. -/
theorem spatialSection_fderiv_ae
    (hbackground : background ∈ boundedCompositionDomain U)
    (b : W) (hb : b ∈ T.region) (v : W) :
    fderiv ℝ (T.spatialSection background U hU G F hG hF) b v =ᵐ[ν] fun z ↦
      (v.val z).2.1 + G (background z, T.fullBoundedValue b z) (v.val z).2.2 +
        fderiv ℝ G (background z, T.fullBoundedValue b z) (0, (v.val z).1)
          (coordinateWeakDerivative b z (0, 1)) +
        fderiv ℝ (fun x : E ↦ F (background z, x)) (T.fullBoundedValue b z) (v.val z).1 := by
  have h := fderiv_stripSpatialSection_ae δ planes 4
    (fiberFeatureBackground (V := E) background)
    (fiberFeatureReader (Z := Z) T.fullBoundedValue)
    (hU.prod isOpen_ball) hG (T.spatialHadamard_smooth U hU F hF) b
    (T.spatialFeatures_mem_domain background U hbackground hb) v
  filter_upwards [h, T.fullBoundedValue_ae b, T.fullBoundedValue_ae v]
    with z hz hvalue hvariation
  simp only [fiberFeatureBackground_apply, fiberFeatureReader_apply, Prod.mk_add_mk,
    zero_add, add_zero] at hz
  have hball : T.fullBoundedValue b z ∈ ball (0 : E) T.radius := by
    rw [T.fullBoundedValue_apply]
    exact T.value_ball hb _
  have hscale (L : (Z × E) →L[ℝ] (E →L[ℝ] E)) (a c : E) :
      L (0, Real.exp (-δ * |z.1|) • a) c =
        L (0, a) (Real.exp (-δ * |z.1|) • c) := by
    rw [show ((0 : Z), Real.exp (-δ * |z.1|) • a) =
      Real.exp (-δ * |z.1|) • ((0 : Z), a) by simp]
    simp only [map_smul, smul_apply]
  have hprincipal :
      fderiv ℝ G (background z, T.fullBoundedValue b z)
          (0, T.fullBoundedValue v z) (b.val z).2.2 =
        fderiv ℝ G (background z, T.fullBoundedValue b z) (0, (v.val z).1)
          (coordinateWeakDerivative b z (0, 1)) := by
    rw [hvariation, hscale]
    simp only [coordinateWeakDerivative, smul_apply, jetDerivativeL_apply,
      zero_smul, one_smul, zero_add]
  have hfactor :
      fiberHadamardFactor F (background z, T.fullBoundedValue b z) (v.val z).1 +
        fderiv ℝ (fiberHadamardFactor F) (background z, T.fullBoundedValue b z)
          (0, T.fullBoundedValue v z) (b.val z).1 =
        fderiv ℝ (fun x : E ↦ F (background z, x)) (T.fullBoundedValue b z) (v.val z).1 := by
    rw [hvariation, hscale, ← hvalue]
    exact fiberHadamardFactor_fderiv_apply hU isOpen_ball (convex_ball 0 T.radius)
      (mem_ball_self T.radius_pos) hF (hbackground (subset_closure (mem_range_self z)))
      hball (v.val z).1
  exact hz.trans (by rw [hprincipal, add_assoc _ _
    (fderiv ℝ (fiberHadamardFactor F) (background z, T.fullBoundedValue b z)
      (0, T.fullBoundedValue v z) (b.val z).1), hfactor])

end JainFirst.NativeInterface.V2.SpatialStripTube
