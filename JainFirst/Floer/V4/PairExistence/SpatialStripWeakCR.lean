module

public import JainFirst.Floer.V4.PairExistence.SpatialStripWeakEquation
public import JainFirst.Native.StripAnalysis.ComplexWeak
import all JainFirst.Native.StripAnalysis.Sobolev
import all JainFirst.Native.BlockCEnergy
import all JainFirst.Floer.Strip

/-!
# Completed strip zeros satisfy the maintained weak CR predicate

The actual weighted jet controls the value and weak derivative in L4 up to both
boundary lines. The real-to-complex weak chain rule then supplies the exact
predicate used by the existing elliptic bootstrap, for every completed zero.
-/

public noncomputable section

open MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold BoundedContinuousFunction

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Analysis JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "W" => StripW1p δ planes 4
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)

private theorem closedStrip_measure_eq_open :
    (volume : Measure Point).restrict closedStrip = volume.restrict openStrip := by
  have hc : closedStrip = (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1 := by
    ext z
    simp [closedStrip]
  rw [hc, ← Native.Slice.Block.restrict_openStrip_eq_closedStrip]

variable (T : SpatialStripTube I (M := M) δ planes)

/-- The actual coordinate value is globally L4 on the closed strip. -/
theorem fullBoundedValue_memLp (hδ : 0 ≤ δ) (b : W) :
    MemLp (T.fullBoundedValue b : Point → E) 4 (volume.restrict closedStrip) := by
  rw [closedStrip_measure_eq_open]
  exact MemLp.ae_eq
    ((stripSobolevValue_ae δ hδ planes 4 b).trans (T.fullBoundedValue_ae b).symm)
    (Lp.memLp (stripSobolevValue δ hδ planes 4 b))

/-- The weak derivative has the same L4 exponent up to both boundary lines. -/
theorem coordinateWeakDerivative_memLp (hδ : 0 ≤ δ) (b : W) :
    MemLp (coordinateWeakDerivative b) 4 (volume.restrict closedStrip) := by
  rw [closedStrip_measure_eq_open]
  exact MemLp.ae_eq (derivativeRawL_ae δ hδ 4 b.val)
    (Lp.memLp (derivativeRawL (V := E) δ hδ 4 b.val))

variable [ProperSpace E]

variable (background : BoundedContinuousFunction Point Z) (U : Set Z)
  (hU : IsOpen U) (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
  (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
  (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))

/-- Every completed zero is a weak CR solution on the actual closed complex
strip in precisely the maintained boundary-bootstrap interface. -/
theorem spatialSection_zero_isWeakCauchyRiemannOn (hδ : 0 ≤ δ)
    (hbackground : background ∈ boundedCompositionDomain U)
    (hzero : ∀ z ∈ closedStrip, F (background z, 0) = 0)
    (b : W) (hb : b ∈ T.region)
    (hsection : T.spatialSection background U hU G F hG hF b = 0) :
    IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z v ↦ G (background (z.re, z.im), v))
      (fun z v ↦ -F (background (z.re, z.im), v))
      (fun z ↦ T.fullBoundedValue b (z.re, z.im)) := by
  apply isWeakCauchyRiemannOn_complexClosedStrip (T.fullBoundedValue b)
    (coordinateWeakDerivative b) (fun z v ↦ G (background z, v))
    (fun z v ↦ -F (background z, v)) (T.fullBoundedValue b).continuous.continuousOn
    (T.fullBoundedValue_memLp hδ b) (coordinateWeakDerivative_memLp hδ b)
    (T.fullBoundedValue_hasWeakFDeriv hδ b)
  filter_upwards [T.spatialSection_zero_weakEquation background U hU G F hG hF
    hbackground hzero b hb hsection] with z hz
  exact eq_neg_of_add_eq_zero_left hz

end JainFirst.NativeInterface.V2.SpatialStripTube
