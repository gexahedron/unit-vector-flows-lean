module

public import JainFirst.Analysis.SpatialJetDerivative
public import JainFirst.Native.StripSpatialSection

/-! The exact noncentral derivative on the native weighted raw-jet completion. -/

public noncomputable section

open MeasureTheory Set
open scoped BoundedContinuousFunction ContDiff ENNReal

namespace JainFirst.Native.StripAnalysis

open NativeInterface.V2 JainFirst.Analysis JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false

variable {V Z : Type} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  (δ : ℝ) (P : Bool → ℝ → Submodule ℝ V) (p : ℝ≥0∞) [Fact (1 ≤ p)]

local notation "ν" => (volume.restrict Floer.openStrip : Measure (ℝ × ℝ))
local notation "W" => StripW1p δ P p

/-- All five actual derivative terms retain the original raw slots. -/
theorem fderiv_stripSpatialSection_ae
    (background : (ℝ × ℝ) →ᵇ Z) (R : W →L[ℝ] ((ℝ × ℝ) →ᵇ Z))
    {G B : Z → V →L[ℝ] V} {U : Set Z} (hU : IsOpen U)
    (hG : ContDiffOn ℝ ∞ G U) (hB : ContDiffOn ℝ ∞ B U)
    (x : W) (hx : x ∈ spatialJetRegion background R U) (v : W) :
    fderiv ℝ (stripSpatialSection δ P p background R G B U hG.continuousOn hB.continuousOn)
      x v =ᵐ[ν] fun z ↦
        (v.val z).2.1 + G (background z + R x z) (v.val z).2.2 +
          fderiv ℝ G (background z + R x z) (R v z) (x.val z).2.2 +
          B (background z + R x z) (v.val z).1 +
          fderiv ℝ B (background z + R x z) (R v z) (x.val z).1 := by
  have h := fderiv_spatialJetSection_ae background R
    (stripRawDs δ P p) (stripRawDt δ P p) (stripRawValue δ P p) hU hG hB x hx v
  filter_upwards [h, stripRawDs_ae δ P p v, stripRawDt_ae δ P p v,
    stripRawValue_ae δ P p v, stripRawDt_ae δ P p x, stripRawValue_ae δ P p x]
    with z hz hds hdt hv hxt hxv
  exact hz.trans (by rw [hds, hdt, hv, hxt, hxv])

end JainFirst.Native.StripAnalysis
