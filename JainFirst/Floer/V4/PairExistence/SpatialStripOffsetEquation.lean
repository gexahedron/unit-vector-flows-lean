module

public import JainFirst.Floer.V4.PairExistence.SpatialStripWeakCR
import all JainFirst.Floer.V4.PairExistence.SpatialStripWeakEquation
import all JainFirst.Native.StripSpatialSection
import all JainFirst.Analysis.LocalHadamardFactor

/-! The actual nonlinear spatial equation at a preglued centre includes
its nonzero geometric centre residual. -/

public noncomputable section

open Filter Function MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Floer JainFirst.Analysis JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "W" => StripW1p δ planes 4
local notation "ν" => (volume.restrict Floer.openStrip : Measure Point)
local notation "Y" => StripLp (E := E) 4

variable (T : SpatialStripTube I (M := M) δ planes)
  (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
  (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
  (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
  (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))

/-- The equation in the same native chart with the actual centre residual
restored. Its input and output are the original growing jet and L4 carriers. -/
def spatialOffsetSection (e : Y) (b : W) : Y :=
  e + T.spatialSection background U hU G F hG hF b

@[simp] theorem spatialOffsetSection_zero (e : Y) :
    T.spatialOffsetSection background U hU G F hG hF e 0 = e := by
  simp [spatialOffsetSection]

theorem spatialOffsetSection_hasFDerivAt_zero (e : Y) (hbackground : background ∈ boundedCompositionDomain U) :
    HasFDerivAt (T.spatialOffsetSection background U hU G F hG hF e)
      (T.spatialLinearization background U hU G F hG hF) 0 :=
  (T.spatialSection_hasFDerivAt_zero background U hU G F hG hF hbackground).const_add e

/-- At every completed state the restored offset produces exactly the
geometric coordinate residual, with its actual weak jet slots. -/
theorem spatialOffsetSection_ae (e : Y)
    (he : (e : Point → E) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) • F (background z,0))
    (hbackground : background ∈ boundedCompositionDomain U) (b : W) (hb : b ∈ T.region) :
    T.spatialOffsetSection background U hU G F hG hF e b =ᵐ[ν] fun z ↦
      (b.val z).2.1 + G (background z,T.fullBoundedValue b z) (b.val z).2.2 +
        Real.exp (δ * |z.1|) • F (background z,T.fullBoundedValue b z) := by
  let f := T.spatialSection background U hU G F hG hF b
  have hraw := stripSpatialSection_ae δ planes 4
    (fiberFeatureBackground (V := E) background) (fiberFeatureReader (Z := Z) T.fullBoundedValue)
    G (fiberHadamardFactor F) (U ×ˢ ball 0 T.radius) hG.continuousOn
    (T.spatialHadamard_smooth U hU F hF).continuousOn b
    (T.spatialFeatures_mem_domain background U hbackground hb)
  filter_upwards [Lp.coeFn_add e f,hraw,he,T.fullBoundedValue_ae b,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet]
    with z hAdd hRaw hCentre hValue hz
  simp only [fiberFeatureBackground_apply,fiberFeatureReader_apply,Prod.mk_add_mk,add_zero,zero_add] at hRaw
  let v := T.fullBoundedValue b z
  have hv : v ∈ ball 0 T.radius := by
    dsimp only [v]
    rw [T.fullBoundedValue_apply]
    exact T.value_ball hb _
  have hFv := sub_eq_fiberHadamardFactor_apply isOpen_ball (convex_ball (0 : E) T.radius)
    (mem_ball_self T.radius_pos) hF (hbackground (subset_closure (mem_range_self z))) hv
  have hMul : Real.exp (δ * |z.1|) * Real.exp (-δ * |z.1|) = 1 := by
    rw [← Real.exp_add,show δ * |z.1| + -δ * |z.1| = 0 by ring,Real.exp_zero]
  have hRead : fiberHadamardFactor F (background z,v) (b.val z).1 =
      Real.exp (δ * |z.1|) • (F (background z,v) - F (background z,0)) := by
    rw [hFv]
    change v = _ at hValue
    rw [hValue,map_smul,smul_smul,hMul,one_smul]
  change (e + f) z = (b.val z).2.1 + G (background z,v) (b.val z).2.2 +
    Real.exp (δ * |z.1|) • F (background z,v)
  change f z = _ at hRaw
  rw [hAdd,Pi.add_apply,hRaw,hCentre,hRead,smul_sub]
  abel

/-- A zero of the restored equation satisfies the actual weak PDE. Its
Sobolev field and both trace conditions are those of the original tube. -/
theorem spatialOffsetSection_zero_weakEquation (e : Y)
    (he : (e : Point → E) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) • F (background z,0))
    (hbackground : background ∈ boundedCompositionDomain U) (b : W) (hb : b ∈ T.region)
    (hzero : T.spatialOffsetSection background U hU G F hG hF e b = 0) :
    ∀ᵐ z ∂ν, coordinateWeakDerivative b z (1,0) +
      G (background z,T.fullBoundedValue b z) (coordinateWeakDerivative b z (0,1)) +
      F (background z,T.fullBoundedValue b z) = 0 := by
  have h := T.spatialOffsetSection_ae background U hU G F hG hF e he hbackground b hb
  rw [hzero] at h
  filter_upwards [h,Lp.coeFn_zero E 4 ν] with z hz h₀
  rw [h₀,Pi.zero_apply] at hz
  have hMul : Real.exp (-δ * |z.1|) * Real.exp (δ * |z.1|) = 1 := by
    rw [← Real.exp_add,show -δ * |z.1| + δ * |z.1| = 0 by ring,Real.exp_zero]
  have hs := congrArg (fun a : E ↦ Real.exp (-δ * |z.1|) • a) hz
  simpa only [coordinateWeakDerivative,smul_apply,StripGluing.Sobolev.jetDerivativeL_apply,one_smul,zero_smul,add_zero,
    zero_add,smul_add,map_smul,smul_smul,hMul,smul_zero] using hs.symm

theorem spatialOffsetSection_zero_isWeakCauchyRiemannOn (e : Y)
    (he : (e : Point → E) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) • F (background z,0))
    (hδ : 0 ≤ δ) (hbackground : background ∈ boundedCompositionDomain U) (b : W) (hb : b ∈ T.region)
    (hzero : T.spatialOffsetSection background U hU G F hG hF e b = 0) :
    IsWeakCauchyRiemannOn 4 complexClosedStrip
      (fun z v ↦ G (background (z.re,z.im),v)) (fun z v ↦ -F (background (z.re,z.im),v))
      (fun z ↦ T.fullBoundedValue b (z.re,z.im)) := by
  apply isWeakCauchyRiemannOn_complexClosedStrip (T.fullBoundedValue b)
    (coordinateWeakDerivative b) (fun z v ↦ G (background z,v)) (fun z v ↦ -F (background z,v))
    (T.fullBoundedValue b).continuous.continuousOn (T.fullBoundedValue_memLp hδ b)
    (coordinateWeakDerivative_memLp hδ b) (T.fullBoundedValue_hasWeakFDeriv hδ b)
  filter_upwards [T.spatialOffsetSection_zero_weakEquation background U hU G F hG hF e he hbackground b hb hzero]
    with z hz
  exact eq_neg_of_add_eq_zero_left hz

end JainFirst.NativeInterface.V2.SpatialStripTube
