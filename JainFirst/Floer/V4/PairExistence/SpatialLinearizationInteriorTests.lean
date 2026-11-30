module

public import JainFirst.Native.StripAnalysis.WeightedComplexTests
public import JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.StripComplexRealization
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection

/-! Classical interior tests for the actual derivative of the weighted spatial section. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff Distributions ENNReal Manifold

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Floer JainFirst.Analysis JainFirst.Native.StripAnalysis JainFirst.UREG

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3100000

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "Ω" => openComplexStrip
local notation "μ" => (volume.restrict openStrip : Measure Point)
local notation "ν" => (Measure.restrict (volume : Measure ℂ) (Ω : Set ℂ))
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The coefficient fields of this genuine spatial derivative satisfy the
interior CR tests in the equivalent complex coordinates, with the original
growing weight and exact unfactored zeroth-order derivative. -/
theorem spatialLinearization_interiorTests
    (S : SpatialStripTube I (M := M) δ planes)
    (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 S.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 S.radius))
    (hBackground : background ∈ boundedCompositionDomain U)
    (hSmooth : ContDiffOn ℝ ∞ background openStrip)
    (hJ : ∀ w ∈ openStrip, (G (background w, 0)).comp (G (background w, 0)) =
      -ContinuousLinearMap.id ℝ E) :
    let L := (nativeComplexStripLpEquiv (V := E) 4).toLinearIsometry.toContinuousLinearMap.comp
      (S.spatialLinearization background U hU G F hG hF)
    ∃ Jcr Scr : ℂ → E →L[ℝ] E,
      ContDiffOn ℝ ∞ Jcr Ω ∧ ContDiffOn ℝ ∞ Scr Ω ∧
      (∀ z ∈ Ω, Jcr z * Jcr z = -1) ∧
      ∀ φ : 𝓓(Ω, E), ∃ x : StripW1p δ planes 4,
        L x =ᵐ[ν] fun z ↦ Real.exp (δ * |z.re|) •
          (fderiv ℝ (φ : ℂ → E) z 1 + Jcr z (fderiv ℝ (φ : ℂ → E) z Complex.I) + Scr z (φ z)) := by
  let e := Complex.equivRealProdCLM
  let H (z : ℂ) : Z × E := (background (e z), 0)
  let Jcr (z : ℂ) := G (H z)
  let Scr (z : ℂ) := fiberHadamardFactor F (H z)
  have he : MapsTo e (Ω : Set ℂ) openStrip := fun z hz ↦ hz
  have hH : ContDiffOn ℝ ∞ H Ω :=
    (hSmooth.comp e.contDiff.contDiffOn he).prodMk contDiffOn_const
  have hDom : MapsTo H (Ω : Set ℂ) (U ×ˢ ball (0 : E) S.radius) := fun z _ ↦
    ⟨hBackground (subset_closure (mem_range_self (e z))), mem_ball_self S.radius_pos⟩
  refine ⟨Jcr, Scr, hG.comp hH hDom,
    (S.spatialHadamard_smooth U hU F hF).comp hH hDom, ?_, ?_⟩
  · intro z hz
    change (G (background (e z), 0)).comp (G (background (e z), 0)) =
      -ContinuousLinearMap.id ℝ E
    exact hJ (e z) (he hz)
  · intro φ
    apply exists_nativeWeight_complexInteriorOperatorTest 4 δ planes (by norm_num)
      (S.spatialLinearization background U hU G F hG hF) Jcr Scr
    intro b
    filter_upwards [S.spatialLinearization_ae background U hU G F hG hF hBackground b] with w hw
    change _ = _ + G (background (e (e.symm w)), 0) _ +
      fiberHadamardFactor F (background (e (e.symm w)), 0) _
    rw [e.apply_symm_apply, fiberHadamardFactor_zero]
    exact hw

end JainFirst.NativeInterface.V2.SpatialStripTube
