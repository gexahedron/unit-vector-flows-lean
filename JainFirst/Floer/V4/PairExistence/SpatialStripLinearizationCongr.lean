module

public import JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-!
# The spatial derivative is independent of auxiliary extensions

Two tubes with the same weighted trace domain and the same geometric
coefficient functions have the same central derivative when their
background features agree almost everywhere on the open strip. The
coefficient neighbourhoods and the tube radii may differ.
-/

@[expose] public noncomputable section

open Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold BoundedContinuousFunction

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Analysis JainFirst.Native.StripAnalysis

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

/-- The literal native derivative depends only on the background on the
strip, not on its extension, the coefficient neighbourhood or the radius
chosen to construct the nonlinear section. -/
theorem spatialLinearization_eq_of_background_ae
    (S R : SpatialStripTube I (M := M) δ planes)
    (b c : Point →ᵇ Z) (U V : Set Z) (hU : IsOpen U) (hV : IsOpen V)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 S.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 S.radius))
    (hG' : ContDiffOn ℝ ∞ G (V ×ˢ ball 0 R.radius))
    (hF' : ContDiffOn ℝ ∞ F (V ×ˢ ball 0 R.radius))
    (hb : b ∈ boundedCompositionDomain U)
    (hc : c ∈ boundedCompositionDomain V)
    (hbc : (b : Point → Z) =ᵐ[ν] c) :
    S.spatialLinearization b U hU G F hG hF =
      R.spatialLinearization c V hV G F hG' hF' := by
  ext1 x
  apply Lp.ext
  filter_upwards [S.spatialLinearization_ae b U hU G F hG hF hb x,
    R.spatialLinearization_ae c V hV G F hG' hF' hc x, hbc] with z hz hz' hbc
  rw [hz, hz', hbc]

end JainFirst.NativeInterface.V2.SpatialStripTube
