module

public import JainFirst.Floer.V4.PairExistence.SpatialStripPhysicalEquation
import all Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! The actual smooth physical equation implies vanishing of the completed section. -/

public noncomputable section

open Filter MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold BoundedContinuousFunction

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)

/-- For a regional state with its actual smooth coordinate value, the
pointwise physical equation is precisely the zero equation in the original
weighted completion. -/
theorem spatialSection_eq_zero_of_stripResidual
    (T : SpatialStripTube I (M := M) δ planes) (A : PairData (form := form))
    (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
    (hδ : 0 ≤ δ) (hbackground : background ∈ boundedCompositionDomain U)
    (hzero : ∀ z ∈ closedStrip, F (background z, 0) = 0)
    (hprincipal : ∀ z ∈ openStrip, ∀ x ∈ ball (0 : E) T.radius,
      G (background z, x) = T.pairPrincipalInFrame A z x)
    (hdisplacement : ∀ z ∈ openStrip, ∀ x ∈ ball (0 : E) T.radius,
      F (background z, x) = T.pairZerothResidualInFrame A z x)
    (b : StripW1p δ planes 4) (hb : b ∈ T.region)
    (hξ : ContDiffOn ℝ ∞ (T.fullBoundedValue b : Point → E) closedStrip)
    (hEquation : ∀ z ∈ openStrip, stripResidual A (T.map b) z = 0) :
    T.spatialSection background U hU G F hG hF b = 0 := by
  have hcore := T.mem_core_of_fullBoundedValue_contDiffOn hδ hb hξ
  have hjet := T.fullBoundedValue_rawJet_of_contDiffOn hδ b hξ
  have hs := T.spatialSection_smoothCore background U hU G F hG hF hbackground hzero
    (T.fullBoundedValue b) b hb hξ hjet
  apply Lp.eq_zero_iff_ae_eq_zero.mpr
  filter_upwards [hs, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hz hmem
  have hgeo := T.frame_stripResidual_eq_featureCoefficients A background G F
    hprincipal hdisplacement hcore (T.fullBoundedValue b) hξ hjet hmem
  rw [← hgeo, hEquation z hmem, _root_.map_zero, smul_zero] at hz
  exact hz

end JainFirst.NativeInterface.V2.SpatialStripTube
