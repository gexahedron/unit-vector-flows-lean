module

public import JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
public import JainFirst.Floer.V4.PairExistence.SpatialStripGeometricSection
import all JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation

/-! The actual coefficient comparison gives the physical weak equation
on the entire completed strip chart region, not only its smooth core. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Floer JainFirst.Analysis

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "μ" => ((volume : Measure Point).restrict openStrip)

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

/-- The section on the same strip tube carries the physical weak
principal part and actual Hamiltonian-corrected zeroth residual. The
two derivatives are the original weighted jet slots of a regional state. -/
theorem spatialOffsetSection_ae_original_pair_coefficients
    (S : SpatialStripTube I (M := M) δ planes) (A : StripData form)
    (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 S.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 S.radius))
    (hB : background ∈ boundedCompositionDomain U)
    (hCoe : ∀ z ∈ openStrip, ∀ v ∈ ball (0 : E) S.radius,
      G (background z, v) = S.pairPrincipalInFrame A z v ∧
      F (background z, v) = S.pairZerothResidualInFrame A z v)
    (e : StripLp (E := E) 4)
    (he : (e : Point → E) =ᵐ[μ] fun z ↦ Real.exp (δ * |z.1|) • F (background z, 0))
    (d : StripW1p δ planes 4) (hd : d ∈ S.region) :
    (S.spatialOffsetSection background U hU G F hG hF e d : Point → E) =ᵐ[μ] fun z ↦
      (d.val z).2.1 +
        S.pairPrincipalInFrame A z (S.fullBoundedValue d z) (d.val z).2.2 +
        Real.exp (δ * |z.1|) • S.pairZerothResidualInFrame A z (S.fullBoundedValue d z) := by
  have h := S.spatialOffsetSection_ae background U hU G F hG hF e he hB d hd
  filter_upwards [h, openStrip_ae] with z hz hStrip
  have hBall : S.fullBoundedValue d z ∈ ball (0 : E) S.radius := by
    rw [S.fullBoundedValue_apply]
    exact S.value_ball hd _
  have hc := hCoe z hStrip (S.fullBoundedValue d z) hBall
  change (S.spatialOffsetSection background U hU G F hG hF e d : Point → E) z = _
  rw [hz, hc.1, hc.2]

end JainFirst.NativeInterface.V2.SpatialStripTube

/-- info: 'JainFirst.NativeInterface.V2.SpatialStripTube.spatialOffsetSection_ae_original_pair_coefficients' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.NativeInterface.V2.SpatialStripTube.spatialOffsetSection_ae_original_pair_coefficients
