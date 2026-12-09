module

public import JainFirst.Floer.V4.PairExistence.SpatialStripGeometricSection
public import JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Floer.V4.PairExistence.SpatialStripGeometricSection
import all JainFirst.Floer.Strip

/-! The derivative in the original relative chart at another actual solution. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Floer JainFirst.Analysis JainFirst.Native.StripAnalysis

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6300000
set_option synthInstance.maxHeartbeats 145000

variable {E H M Z : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E} {σ : SmoothTwoForm I M}

local notation "Point" => (ℝ × ℝ)
local notation "W" => StripW1p δ planes 4
local notation "Y" => StripLp (E := E) 4
local notation "μ" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (S : SpatialStripTube I (M := M) δ planes)
  (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
  (A : StripData (I := I) (M := M) σ)
  (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
  (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 S.radius))
  (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 S.radius))
  (hBg : background ∈ boundedCompositionDomain U)

include hBg in
/-- The current fixed-parameter spatial completion subtracts only the
residual of the original zero displacement. Its exact derivative still
uses the current pair's unfactored geometric coefficients. -/
theorem spatialSection_ae_subtract_background
    (hPG : ∀ w ∈ openStrip, ∀ x ∈ ball (0 : E) S.radius,
      G (background w, x) = S.pairPrincipalInFrame A w x)
    (hPF : ∀ w ∈ openStrip, ∀ x ∈ ball (0 : E) S.radius,
      F (background w, x) = S.pairZerothResidualInFrame A w x)
    (b : W) (hb : b ∈ S.core) :
    S.spatialSection background U hU G F hG hF b =ᵐ[μ] fun w ↦
      Real.exp (δ * |w.1|) • (S.frame b w (stripResidual A (S.map b) w) -
        S.frame 0 w (stripResidual A (S.map 0) w)) := by
  obtain ⟨ξ, hξ, hJet⟩ := S.core_realized hb
  have h0 : ((0 : W).val : Point → E × E × E) =ᵐ[μ] stripJet δ (fun _ ↦ 0) :=
    (Lp.coeFn_zero (E × E × E) 4 μ).trans (Eventually.of_forall fun w ↦ by
      simp [stripJet]
      rfl)
  unfold spatialSection
  have h := stripSpatialSection_smoothCore δ planes 4 (fiberFeatureBackground (V := E) background)
    (fiberFeatureReader (Z := Z) S.fullBoundedValue) G (fiberHadamardFactor F)
    (U ×ˢ ball 0 S.radius) hG.continuousOn (S.spatialHadamard_smooth U hU F hF).continuousOn
    ξ b (S.spatialFeatures_mem_domain background U hBg (S.core_subset_region hb)) hJet
  filter_upwards [h, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with w hw hwS
  have hwC := Ioo_subset_Icc_self hwS
  have hx : ξ w ∈ ball 0 S.radius :=
    S.value_smooth ξ b hξ hJet ⟨w, hwC⟩ ▸ S.value_ball (S.core_subset_region hb) ⟨w, hwC⟩
  have hFactor := sub_eq_fiberHadamardFactor_apply isOpen_ball (convex_ball (0 : E) S.radius)
    (mem_ball_self S.radius_pos) hF (hBg (subset_closure (mem_range_self w))) hx
  have hc := S.frame_stripResidual_eq_featureCoefficients A background G F hPG hPF hb ξ hξ hJet hwS
  have hc₀ := S.frame_stripResidual_eq_featureCoefficients A background G F hPG hPF
    S.zero_mem_core (fun _ ↦ 0) contDiffOn_const h0 hwS
  simp only [fderivWithin_const_apply, zero_apply, _root_.map_zero, zero_add] at hc₀
  simp only [fiberFeatureBackground_apply, fiberFeatureReader_apply, Prod.mk_add_mk,
    add_zero, zero_add, S.fullBoundedValue_smooth ξ b hξ hJet hwC, ← hFactor] at hw
  rw [hw, hc, hc₀]
  congr 1
  abel

include hBg in
/-- On the open portion of the original native tube, the true current
section and its current fixed-parameter spatial completion differ by the
single constant background residual. Their Fréchet derivatives coincide. -/
theorem fderiv_eq_currentSpatialSection
    (hPG : ∀ w ∈ openStrip, ∀ x ∈ ball (0 : E) S.radius,
      G (background w, x) = S.pairPrincipalInFrame A w x)
    (hPF : ∀ w ∈ openStrip, ∀ x ∈ ball (0 : E) S.radius,
      F (background w, x) = S.pairZerothResidualInFrame A w x)
    (V₀ : Set W) (hV : IsOpen V₀) (h0 : 0 ∈ V₀) (hVsub : V₀ ⊆ S.region)
    (C : W → Y) (hC : ContDiffOn ℝ ∞ C V₀)
    (hResidual : ∀ b ∈ V₀ ∩ S.core, C b =ᵐ[μ] fun w ↦
      Real.exp (δ * |w.1|) • S.frame b w (stripResidual A (S.map b) w)) :
    ∀ b ∈ V₀, fderiv ℝ C b = fderiv ℝ (S.spatialSection background U hU G F hG hF) b := by
  let s := S.spatialSection background U hU G F hG hF
  have hs : ContDiffOn ℝ ∞ s V₀ := (S.spatialSection_smooth background U hU G F hG hF hBg).mono hVsub
  have heq : EqOn C (fun b ↦ s b + C 0) (V₀ ∩ S.core) := by
    intro b hb
    apply Lp.ext
    filter_upwards [hResidual b hb, hResidual 0 ⟨h0, S.zero_mem_core⟩,
      Lp.coeFn_add (s b) (C 0),
      S.spatialSection_ae_subtract_background background U hU A G F hG hF hBg hPG hPF b hb.2]
      with w hb₁ hb₀ hadd hs'
    change (s b : Point → E) w = _ at hs'
    rw [hb₁, hadd]
    change _ = (s b : Point → E) w + (C 0 : Point → E) w
    rw [hs', hb₀, ← smul_add, sub_add_cancel]
  have hDense : V₀ ⊆ closure (V₀ ∩ S.core) := by
    intro b hb
    apply mem_closure_iff_nhds.2
    intro N hN
    obtain ⟨x, hx⟩ := mem_closure_iff_nhds.1 (S.region_subset_closure_core (hVsub hb))
      (N ∩ V₀) (inter_mem hN (hV.mem_nhds hb))
    exact ⟨x, hx.1.1, hx.1.2, hx.2⟩
  have heq' := heq.of_subset_closure hC.continuousOn (hs.continuousOn.add continuousOn_const)
    inter_subset_left hDense
  intro b hb
  have hEqN := heq'.eventuallyEq_of_mem (hV.mem_nhds hb)
  have hd := (hs.contDiffAt (hV.mem_nhds hb)).differentiableAt (by simp)
  exact ((hd.hasFDerivAt.add_const (C 0)).congr_of_eventuallyEq hEqN).fderiv

end JainFirst.NativeInterface.V2.SpatialStripTube
