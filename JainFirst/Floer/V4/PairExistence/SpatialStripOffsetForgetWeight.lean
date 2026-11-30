module

public import JainFirst.Floer.V4.PairExistence.SpatialStripOffsetEquation
public import JainFirst.Floer.V4.PairExistence.SpatialStripDirectionalValue

/-! Forgetting the symmetric native weight preserves the exact displaced
nonlinear residual and therefore its geometric zeros. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Floer JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4800000

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Target" => StripLp (E := E) 4

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

/-- The nonlinear equation commutes with the exact value and full-jet
forgetting map. The equation at weight zero therefore compares arbitrary
nearby strips to the true correction made at the originally chosen weight. -/
theorem spatialOffsetSection_forgetWeight
    (S : SpatialStripTube I (M := M) δ planes) (T : SpatialStripTube I (M := M) 0 planes)
    (hδ : |(0 : ℝ)| ≤ δ-0)
    (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
    (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
    (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 S.radius))
    (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 S.radius))
    (hG₀ : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
    (hF₀ : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
    (e : Target)
    (he : (e : Point → E) =ᵐ[ν] fun z ↦ Real.exp (δ*|z.1|) • F (background z,0))
    (hBackground : background ∈ boundedCompositionDomain U)
    (b : StripW1p δ planes 4) (hb : b ∈ S.region)
    (hb₀ : stripDirectionalSource δ 0 0 hδ planes 4 b ∈ T.region) :
    T.spatialOffsetSection background U hU G F hG₀ hF₀ (stripDirectionalTarget δ 0 0 hδ 4 e)
        (stripDirectionalSource δ 0 0 hδ planes 4 b) =
      stripDirectionalTarget δ 0 0 hδ 4 (S.spatialOffsetSection background U hU G F hG hF e b) := by
  let v := stripDirectionalSource δ 0 0 hδ planes 4 b
  let E₀ := stripDirectionalTarget (E := E) δ 0 0 hδ 4
  let e₀ := E₀ e
  let e₁ := S.spatialOffsetSection background U hU G F hG hF e b
  have hRatio (z : Point) : stripDirectionalRatio δ 0 0 z = Real.exp (-δ*|z.1|) := by
    simp [stripDirectionalRatio]
  have hScalar (z : Point) : Real.exp (-δ*|z.1|)*Real.exp (δ*|z.1|) = 1 := by
    rw [← Real.exp_add,show -δ*|z.1|+δ*|z.1| = 0 by ring,Real.exp_zero]
  have he₀ : (e₀ : Point → E) =ᵐ[ν] fun z ↦ Real.exp (0*|z.1|) • F (background z,0) := by
    filter_upwards [stripDirectionalTarget_ae δ 0 0 hδ 4 e,he] with z h₀ h₁
    change e₀ z = _ at h₀
    rw [h₀,h₁,hRatio,smul_smul,hScalar,zero_mul,Real.exp_zero]
  have hVal := S.fullBoundedValue_directional_on_openStrip T hδ b
  apply Lp.ext
  filter_upwards [T.spatialOffsetSection_ae background U hU G F hG₀ hF₀ e₀ he₀ hBackground v hb₀,
    S.spatialOffsetSection_ae background U hU G F hG hF e he hBackground b hb,
    stripDirectionalSource_ae δ 0 0 hδ planes 4 b,
    stripDirectionalTarget_ae δ 0 0 hδ 4 e₁,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z h₀ h₁ hJ hE hz
  have hEq : T.fullBoundedValue v z = S.fullBoundedValue b z := by
    simpa only [zero_mul,Real.exp_zero,one_smul] using hVal hz
  change v.val z = _ at hJ
  change E₀ e₁ z = _ at hE
  change T.spatialOffsetSection background U hU G F hG₀ hF₀ e₀ v z = E₀ e₁ z
  rw [h₀,hE,show e₁ z = _ from h₁,hEq,hJ,hRatio]
  simp only [zero_smul,add_zero,Prod.smul_snd,Prod.smul_fst,zero_mul,Real.exp_zero,one_smul,
    map_smul,smul_add,smul_smul,hScalar]

end JainFirst.NativeInterface.V2.SpatialStripTube
