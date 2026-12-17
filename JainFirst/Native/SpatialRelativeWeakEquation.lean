module

public import JainFirst.Native.SpatialRelativeSection
public import JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
import all JainFirst.Native.SpatialRelativeSection
import all JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
import all JainFirst.Analysis.RelativeCoefficientSubtract

/-!
# The uncut relative equation on every completed spatial state

Exact freezing removes the longitudinal cutoff from the nonlinear
relative section throughout the completed chart. The resulting formula
uses the original weighted raw jets. Every zero therefore solves the
physical coefficient equation with the genuine weak derivative.
-/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripRawDt stripRawDt_ae)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M Z Λ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "W" => StripW1p δ planes 4
local notation "Y" => StripLp (E := E) 4
local notation "ν" => (volume.restrict openStrip : Measure Point)

variable (S : SpatialStripTube I (M := M) δ planes)
  (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U) (rParam : Λ)
  (G : Λ × (Z × E) → E →L[ℝ] E) (F : Λ × (Z × E) → E)
  (hG : ContDiffOn ℝ ∞ G (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
  (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))

/-- The literal uncut coordinate residual at every completed state; no
smooth-core representation of the state is required. -/
theorem spatialRelativeSection_ae (L : ℝ)
    (hbackground : background ∈ boundedCompositionDomain U)
    (hzero : ∀ z ∈ closedStrip, F (rParam, background z, 0) = 0)
    (b : W) (hb : b ∈ S.region) (param : Λ)
    (hfreeze : ∀ z ∈ openStrip, L ≤ |z.1| →
      F (param, background z, S.fullBoundedValue b z) =
        F (rParam, background z, S.fullBoundedValue b z)) :
    S.spatialRelativeSection background U hU rParam G F hG hF L (b, param) =ᵐ[ν] fun z ↦
      (b.val z).2.1 + G (param, background z, S.fullBoundedValue b z) (b.val z).2.2 +
        Real.exp (δ * |z.1|) • F (param, background z, S.fullBoundedValue b z) := by
  have hCentre : ((0 : Y) : Point → E) =ᵐ[ν]
      fun z ↦ Real.exp (δ * |z.1|) • F (rParam, background z, 0) := by
    filter_upwards [Lp.coeFn_zero E 4 ν,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hzS
    rw [hz, Pi.zero_apply, hzero z (Ioo_subset_Icc_self hzS), smul_zero]
  have hbase := S.spatialOffsetSection_ae background U hU
    (fun q ↦ G (rParam, q)) (fun q ↦ F (rParam, q))
    (contDiffOn_coeff_freeze rParam hG) (contDiffOn_coeff_freeze rParam hF)
    0 hCentre hbackground b hb
  simp only [spatialOffsetSection, zero_add] at hbase
  have hc := S.spatialRelativeFeature_range background U hb hbackground param
  have hrelative := relativeJetSection_ae
    (fiberFeatureBackground (V := E) background)
    (fiberFeatureReader (Z := Z) S.fullBoundedValue)
    (S.spatialSection background U hU (fun q ↦ G (rParam, q)) (fun q ↦ F (rParam, q))
      (contDiffOn_coeff_freeze rParam hG) (contDiffOn_coeff_freeze rParam hF))
    (stripRawDt δ planes 4) ((memLp_relativeWindowWeight δ L).toLp _)
    (relativeCoefficientSubtract rParam G) (relativeValueCoefficient rParam F)
    (univ ×ˢ (U ×ˢ ball (0 : E) S.radius))
    (contDiffOn_relativeCoefficientSubtract rParam hG).continuousOn
    (contDiffOn_relativeValueCoefficient rParam hF).continuousOn
    (b, param) hc.1 hc.2.1 hc.2.2
  filter_upwards [hrelative, hbase, stripRawDt_ae δ planes 4 b,
    (memLp_relativeWindowWeight δ L).coeFn_toLp,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hz hb₀ hdt hw hzS
  rw [show S.spatialRelativeSection background U hU rParam G F hG hF L (b, param) z = _ from hz,
    hb₀, hdt, hw]
  simp only [fiberFeatureBackground_apply, fiberFeatureReader_apply, Prod.mk_add_mk,
    add_zero, zero_add, relativeCoefficientSubtract, relativeValueCoefficient, sub_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply]
  have hcut : relativeWindowCutoff L z •
      (F (param, background z, S.fullBoundedValue b z) -
        F (rParam, background z, S.fullBoundedValue b z)) =
      F (param, background z, S.fullBoundedValue b z) -
        F (rParam, background z, S.fullBoundedValue b z) := by
    rcases le_total |z.1| L with h | h
    · rw [relativeWindowCutoff_eq_one h, one_smul]
    · rw [hfreeze z hzS h, sub_self, smul_zero]
  rw [mul_smul, hcut, smul_sub]
  abel

/-- Every zero of the completed relative section solves the actual
coefficient equation with its original Sobolev weak derivative. -/
theorem spatialRelativeSection_zero_weakEquation (L : ℝ)
    (hbackground : background ∈ boundedCompositionDomain U)
    (hzero : ∀ z ∈ closedStrip, F (rParam, background z, 0) = 0)
    (b : W) (hb : b ∈ S.region) (param : Λ)
    (hfreeze : ∀ z ∈ openStrip, L ≤ |z.1| →
      F (param, background z, S.fullBoundedValue b z) =
        F (rParam, background z, S.fullBoundedValue b z))
    (hsection : S.spatialRelativeSection background U hU rParam G F hG hF L (b, param) = 0) :
    ∀ᵐ z ∂ν, coordinateWeakDerivative b z (1, 0) +
      G (param, background z, S.fullBoundedValue b z) (coordinateWeakDerivative b z (0, 1)) +
      F (param, background z, S.fullBoundedValue b z) = 0 := by
  have h := S.spatialRelativeSection_ae background U hU rParam G F hG hF L
    hbackground hzero b hb param hfreeze
  rw [hsection] at h
  filter_upwards [h, Lp.coeFn_zero E 4 ν] with z hz h₀
  rw [h₀, Pi.zero_apply] at hz
  have hMul : Real.exp (-δ * |z.1|) * Real.exp (δ * |z.1|) = 1 := by
    rw [← Real.exp_add, show -δ * |z.1| + δ * |z.1| = 0 by ring, Real.exp_zero]
  have hs := congrArg (fun a : E ↦ Real.exp (-δ * |z.1|) • a) hz
  simpa only [coordinateWeakDerivative, smul_apply, StripGluing.Sobolev.jetDerivativeL_apply,
    one_smul, zero_smul, add_zero, zero_add, smul_add, map_smul, smul_smul, hMul, smul_zero]
    using hs.symm

end JainFirst.NativeInterface.V2.SpatialStripTube
