module

public import JainFirst.Floer.V4.PairExistence.SpatialStripStateDerivative
public import JainFirst.Analysis.SpatialCoefficientFirstJet
public import JainFirst.Native.StripAnalysis.FibreGaugeIndex
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Native.StripAnalysis.FibrePartition

/-!
# Completed conjugacy of the actual nonlinear strip derivatives

The pointwise four-term identity transports the actual Fréchet derivatives
on the original weighted completion, with every raw jet slot retained.
-/

public noncomputable section

open Function Manifold MeasureTheory Metric Set
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripFibreJetField stripFibreFieldTransport_ae)

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E H M Z Z' : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup Z'] [NormedSpace ℝ Z'] [ProperSpace Z']
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {P Q : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "μ" => (volume.restrict Floer.openStrip : Measure Point)

variable (T : SpatialStripTube I (M := M) δ P) (T' : SpatialStripTube I (M := M) δ Q)
  (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
  (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
  (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
  (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
  (background' : Point →ᵇ Z') (U' : Set Z') (hU' : IsOpen U')
  (G' : Z' × E → E →L[ℝ] E) (F' : Z' × E → E)
  (hG' : ContDiffOn ℝ ∞ G' (U' ×ˢ ball 0 T'.radius))
  (hF' : ContDiffOn ℝ ∞ F' (U' ×ˢ ball 0 T'.radius))

/-- A geometric first-jet identity gives equality of the full actual
completed derivatives through the genuine fibre maps. -/
theorem spatialSection_fderiv_intertwines_fibreMap
    (hbackground : background ∈ boundedCompositionDomain U)
    (hbackground' : background' ∈ boundedCompositionDomain U')
    (b : StripW1p δ P 4) (hb : b ∈ T.region)
    (c : StripW1p δ Q 4) (hc : c ∈ T'.region)
    (A : StripFibreMap P Q)
    (hSymbol : ∀ᵐ z ∂μ, ∀ j : E × E × E,
      spatialCoefficientFirstJet G' F' (background' z) (T'.fullBoundedValue c z)
          (coordinateWeakDerivative c z (0, 1)) (stripFibreJetField A.toFun z j) =
        A.toFun z (spatialCoefficientFirstJet G F (background z) (T.fullBoundedValue b z)
          (coordinateWeakDerivative b z (0, 1)) j)) :
    (fderiv ℝ (T'.spatialSection background' U' hU' G' F' hG' hF') c).comp
        (A.sourceMap δ 4) =
      (A.targetMap 4).comp
        (fderiv ℝ (T.spatialSection background U hU G F hG hF) b) := by
  ext1 v
  let w := A.sourceMap δ 4 v
  apply Lp.ext
  filter_upwards [T'.spatialSection_fderiv_ae background' U' hU' G' F' hG' hF'
      hbackground' c hc w,
    T.spatialSection_fderiv_ae background U hU G F hG hF hbackground b hb v,
    stripFibreFieldTransport_ae A.toFun A.smooth A.jetBound δ P Q A.mapsPlanes 4 v,
    A.targetMap_ae 4 (fderiv ℝ (T.spatialSection background U hU G F hG hF) b v),
    hSymbol] with z hnew hold hraw htarget hsym
  change w.val z = stripFibreJetField A.toFun z (v.val z) at hraw
  change fderiv ℝ (T'.spatialSection background' U' hU' G' F' hG' hF') c w z =
    A.targetMap 4 (fderiv ℝ (T.spatialSection background U hU G F hG hF) b v) z
  change fderiv ℝ (T'.spatialSection background' U' hU' G' F' hG' hF') c w z =
    spatialCoefficientFirstJet G' F' (background' z) (T'.fullBoundedValue c z)
      (coordinateWeakDerivative c z (0, 1)) (w.val z) at hnew
  change fderiv ℝ (T.spatialSection background U hU G F hG hF) b v z =
    spatialCoefficientFirstJet G F (background z) (T.fullBoundedValue b z)
      (coordinateWeakDerivative b z (0, 1)) (v.val z) at hold
  rw [hnew, hraw, htarget, hold]
  exact hsym _

end JainFirst.NativeInterface.V2.SpatialStripTube
