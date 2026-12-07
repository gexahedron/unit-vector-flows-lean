module

public import JainFirst.Pairwise.NativeSelectedContinuationSectionTube
public import JainFirst.Pairwise.NativeRelativeContinuationSectionGerm
public import JainFirst.Pairwise.NativeSelectedContinuationSectionCore
public import JainFirst.Pairwise.HamiltonianImageContinuationWeightedSection
public import JainFirst.Unconditional.ContinuationData.PerturbationCore
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Native.BlockF2ClosedCore
import all JainFirst.Native.BlockC2Geometry

/-!
# The completed section in a parameter-dependent physical tube

Each parameter acts on the same completed state space through a genuine
source-dependent target gauge. The section uses the supplied jointly smooth
finite coefficients, read back locally from the resulting physical tube.
Its parameter derivative differentiates the whole framed residual, including
the varying map and frame. No transformed continuation datum is introduced.
The local coefficient-freezing and physical chart inputs remain explicit.
-/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Analysis JainFirst.Unconditional.ContinuationData
open JainFirst.Native.Slice.Block (closedStrip_subset_closure)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

variable {E H M Z Λ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "W" => StripW1p δ planes 4
local notation "Y" => StripLp (E := E) 4
local notation "ν" => (volume.restrict openStrip : Measure Point)

variable (S : SpatialStripTube I (M := M) δ planes)

variable (D : Λ → ContinuationData form) (param₀ : Λ)
  (g : Λ → ContinuationTubeGauge I (M := M))
  {lower upper : ChordInterval → Set M} {input output : C(ChordInterval, M)}
  (u : ContinuationStrip (D param₀) lower upper input output)
  (hMap : (S.postcomposeContinuationGauge (g param₀)).map 0 = u.map)
  (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U)
  (G : Λ × (Z × E) → E →L[ℝ] E) (F : Λ × (Z × E) → E)
  (hG : ContDiffOn ℝ ∞ G (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
  (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
  (hBg : background ∈ boundedCompositionDomain U)
  (V : Set Λ) (hV : V ∈ 𝓝 param₀)
  (hGnative : ∀ a ∈ V, ∀ z, z ∈ openStrip → ∀ x ∈ ball (0 : E) S.radius,
    G (a, background z, x) =
      (S.postcomposeContinuationGauge (g a)).continuationPrincipalInFrame (D a) z x)
  (hFnative : ∀ a ∈ V, ∀ z, z ∈ openStrip → ∀ x ∈ ball (0 : E) S.radius,
    F (a, background z, x) =
      (S.postcomposeContinuationGauge (g a)).continuationZerothResidualInFrame (D a) z x)

omit [ProperSpace E] [ProperSpace Z] in
include u hMap hF hBg hV hFnative in
private theorem nativeRelativeContinuation_gaugeCenterCoefficient_zero :
    ∀ z ∈ closedStrip, F (param₀, background z, 0) = 0 := by
  have hzero : EqOn (fun z ↦ F (param₀, background z, 0)) (fun _ ↦ 0) openStrip := by
    intro z hz
    change F (param₀, background z, 0) = 0
    have hres : continuationNativeResidual (D param₀)
        ((S.postcomposeContinuationGauge (g param₀)).map 0) z = 0 := by
      rw [hMap]
      exact u.equation z hz
    rw [hFnative param₀ (mem_of_mem_nhds hV) z hz 0 (mem_ball_self S.radius_pos),
      (S.postcomposeContinuationGauge (g param₀)).continuationZerothResidualInFrame_eq_framed_origin
        (D param₀) hz, hres, _root_.map_zero]
  have hc : ContinuousOn (fun z ↦ F (param₀, background z, 0)) closedStrip :=
    hF.continuousOn.comp
      (continuousOn_const.prodMk (background.continuous.continuousOn.prodMk continuousOn_const))
      (fun z _ ↦ ⟨mem_univ _, hBg (subset_closure (mem_range_self z)), mem_ball_self S.radius_pos⟩)
  exact hzero.of_subset_closure hc continuousOn_const
    (fun _ hz ↦ Ioo_subset_Icc_self hz) closedStrip_subset_closure

variable (R : ℝ)
  (hfreeze : ∀ a ∈ V, ∀ z ∈ openStrip, R ≤ |z.1| → ∀ x ∈ ball (0 : E) S.radius,
    F (a, background z, x) = F (param₀, background z, x))

include u hMap hBg hGnative hFnative hV hfreeze in
/-- Joint smooth realization of the original residual on the completed
state space while the physical tube varies with the original parameter.
The derivative reads the entire gauge-dependent framed residual. Its
weight, state coordinates, center parameter and local support are retained. -/
theorem nativeRelativeContinuation_gaugeSection_realizes :
    let Ψ := S.spatialRelativeSection background U hU param₀ G F hG hF R
    let L := S.spatialLinearization background U hU (fun x ↦ G (param₀, x))
      (fun x ↦ F (param₀, x)) (contDiffOn_coeff_freeze param₀ hG) (contDiffOn_coeff_freeze param₀ hF)
    ContDiffOn ℝ ∞ Ψ (S.region ×ˢ (univ : Set Λ)) ∧
    HasFDerivAt (fun b ↦ Ψ (b, param₀)) L 0 ∧
    (∀ b ∈ S.core, ∀ a : Λ, a ∈ V →
      ContMDiffOn 𝓘(ℝ, Point) I ∞
        (stripMap ((S.postcomposeContinuationGauge (g a)).map b)) closedStrip ∧
      Ψ (b, a) =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        (S.postcomposeContinuationGauge (g a)).frame b z
          (continuationNativeResidual (D a)
            ((S.postcomposeContinuationGauge (g a)).map b) z)) ∧
    (∀ b : W, L b =ᵐ[ν] fun z ↦
      (b.val z).2.1 + G (param₀, background z, 0) (b.val z).2.2 +
        fderiv ℝ (fun x : E ↦ F (param₀, background z, x)) 0 (b.val z).1) ∧
    (∃ dParam : Λ →L[ℝ] Y, HasFDerivAt (fun a ↦ Ψ (0, a)) dParam param₀ ∧
      ∀ a : Λ, dParam a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        fderiv ℝ (fun a' ↦ ((S.postcomposeContinuationGauge (g a')).frame 0 z : E ≃L[ℝ] E)
          (continuationNativeResidual (D a')
            ((S.postcomposeContinuationGauge (g a')).map 0) z)) param₀ a) := by
  dsimp only
  refine ⟨S.spatialRelativeSection_contDiffOn background U hU param₀ G F hG hF R hBg,
    S.spatialRelativeSection_state_at_center background U hU param₀ G F hG hF R hBg,
    ?_, S.spatialLinearization_ae background U hU _ _ _ _ hBg, ?_⟩
  · intro b hb a ha
    refine ⟨(S.postcomposeContinuationGauge (g a)).map_smooth_on_core hb, ?_⟩
    obtain ⟨ξ, hξ, hjet⟩ := S.core_realized hb
    let hb' := S.core_subset_region hb
    have hx (z : Point) (hz : z ∈ openStrip) : ξ z ∈ ball 0 S.radius :=
      S.value_smooth ξ b hξ hjet ⟨z, Ioo_subset_Icc_self hz⟩ ▸
        S.value_ball hb' ⟨z, Ioo_subset_Icc_self hz⟩
    have hzero := S.nativeRelativeContinuation_gaugeCenterCoefficient_zero D param₀ g u hMap background U F hF hBg V hV hFnative
    have hAE := S.spatialRelativeSection_smoothCore background U hU param₀ G F hG hF
      R hBg hzero ξ b hb' a hξ hjet
      (fun z hz hfar ↦ hfreeze a ha z hz hfar (ξ z) (hx z hz))
    filter_upwards [hAE, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hFormula hz
    have hNative := (S.postcomposeContinuationGauge (g a)).frame_continuationResidual_eq_coefficients
      (D a) hb ξ hξ hjet hz
    rw [hGnative a ha z hz (ξ z) (hx z hz), hFnative a ha z hz (ξ z) (hx z hz)] at hFormula
    exact hFormula.trans (congrArg (Real.exp (δ * |z.1|) • ·) hNative.symm)
  · obtain ⟨dParam, hd, he⟩ :=
      S.spatialRelativeSection_parameter_at_center_uncut_of_eventuallyEq background U hU param₀ G F hG hF R hBg
        (fun z hz hfar ↦ by
          filter_upwards [hV] with a ha
          exact hfreeze a ha z hz hfar 0 (mem_ball_self S.radius_pos))
    refine ⟨dParam, hd, fun a ↦ ?_⟩
    filter_upwards [he a, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z h hz
    have heq : (fun a' ↦ F (a', background z, 0)) =ᶠ[𝓝 param₀]
        (fun a' ↦ ((S.postcomposeContinuationGauge (g a')).frame 0 z : E ≃L[ℝ] E)
          (continuationNativeResidual (D a')
            ((S.postcomposeContinuationGauge (g a')).map 0) z)) := by
      filter_upwards [hV] with a' ha'
      exact (hFnative a' ha' z hz 0 (mem_ball_self S.radius_pos)).trans
        ((S.postcomposeContinuationGauge (g a')).continuationZerothResidualInFrame_eq_framed_origin
          (D a') hz)
    rwa [heq.fderiv_eq] at h


include u hMap hBg hGnative hFnative hV hfreeze in
/-- The actual joint derivative is the coproduct of the unchanged state
operator and the derivative of the ENTIRE physical framed residual. Both
map motion and frame motion are inside the differentiated expression. -/
theorem nativeRelativeContinuation_gaugeSection_jointAtCenter :
    let Ψ := S.spatialRelativeSection background U hU param₀ G F hG hF R
    let L := S.spatialLinearization background U hU (fun x ↦ G (param₀, x))
      (fun x ↦ F (param₀, x)) (contDiffOn_coeff_freeze param₀ hG) (contDiffOn_coeff_freeze param₀ hF)
    Ψ (0, param₀) = 0 ∧
    ∃ B : Λ →L[ℝ] Y, HasFDerivAt Ψ (L.coprod B) (0, param₀) ∧
      ∀ a : Λ, B a =ᵐ[ν] fun z ↦ Real.exp (δ * |z.1|) •
        fderiv ℝ (fun a' ↦ ((S.postcomposeContinuationGauge (g a')).frame 0 z : E ≃L[ℝ] E)
          (continuationNativeResidual (D a')
            ((S.postcomposeContinuationGauge (g a')).map 0) z)) param₀ a := by
  let Ψ := S.spatialRelativeSection background U hU param₀ G F hG hF R
  obtain ⟨hSmooth, hL, hCore, _, B, hB, hBformula⟩ :=
    S.nativeRelativeContinuation_gaugeSection_realizes D param₀ g u hMap background U hU G F hG hF
      hBg V hV hGnative hFnative R hfreeze
  let center : W × Λ := (0, param₀)
  have hc : center ∈ S.region ×ˢ (univ : Set Λ) := ⟨S.zero_mem_region, mem_univ _⟩
  have hd : HasFDerivAt Ψ (fderiv ℝ Ψ center) center :=
    ((hSmooth.contDiffAt ((S.region_isOpen.prod isOpen_univ).mem_nhds hc)).differentiableAt
      (by simp)).hasFDerivAt
  have hSL : HasFDerivAt (fun b : W ↦ (b, param₀)) (ContinuousLinearMap.inl ℝ W Λ) 0 :=
    hasFDerivAt_prodMk_left 0 param₀
  have hPL : HasFDerivAt (fun a : Λ ↦ ((0 : W), a)) (ContinuousLinearMap.inr ℝ W Λ) param₀ :=
    hasFDerivAt_prodMk_right 0 param₀
  have hdState : HasFDerivAt (fun b : W ↦ Ψ (b, param₀))
      ((fderiv ℝ Ψ center).comp (ContinuousLinearMap.inl ℝ W Λ)) 0 :=
    hd.comp (0 : W) hSL
  have hdParam : HasFDerivAt (fun a : Λ ↦ Ψ (0, a))
      ((fderiv ℝ Ψ center).comp (ContinuousLinearMap.inr ℝ W Λ)) param₀ :=
    hd.comp param₀ hPL
  let L := S.spatialLinearization background U hU (fun x ↦ G (param₀, x))
    (fun x ↦ F (param₀, x)) (contDiffOn_coeff_freeze param₀ hG) (contDiffOn_coeff_freeze param₀ hF)
  have hAeq : (fderiv ℝ Ψ center).comp (ContinuousLinearMap.inl ℝ W Λ) = L :=
    hdState.unique hL
  have hBeq : (fderiv ℝ Ψ center).comp (ContinuousLinearMap.inr ℝ W Λ) = B :=
    hdParam.unique hB
  refine ⟨?_, B, ?_, hBformula⟩
  · apply Lp.ext
    filter_upwards [(hCore 0 S.zero_mem_core param₀ (mem_of_mem_nhds hV)).2, Lp.coeFn_zero E 4 ν,
      ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hFormula hzero hz
    have hres : continuationNativeResidual (D param₀)
        ((S.postcomposeContinuationGauge (g param₀)).map 0) z = 0 := by
      rw [hMap]
      exact u.equation z hz
    rw [hFormula, hzero, hres, _root_.map_zero, smul_zero]
    rfl
  · rwa [← ContinuousLinearMap.coprod_comp_inl_inr (fderiv ℝ Ψ center), hAeq, hBeq] at hd

end JainFirst.NativeInterface.V2.SpatialStripTube

