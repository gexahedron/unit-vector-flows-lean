module

public import JainFirst.Analysis.RelativeJetSection
public import JainFirst.Analysis.RelativeCoefficientSubtract
import all JainFirst.Analysis.RelativeCoefficientSubtract
public import JainFirst.Floer.V4.PairExistence.SpatialRelativeWindow
public import JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.Native.StripSpatialSection
import all JainFirst.Native.StripNonlinearSection
import Mathlib.Analysis.Calculus.ContDiff.Operations

/-! A genuine joint relative section on the same native completed spatial chart. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open JainFirst.Analysis JainFirst.Floer JainFirst.Floer.V4 JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripRawDt stripRawDt_ae)

set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
set_option maxHeartbeats 2500000

variable {E H M Z Λ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local notation "Point" => (ℝ × ℝ)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "W" => StripW1p δ planes 4
local notation "Y" => StripLp (E := E) 4

/-- The actual joint section starts with the fixed-reference residual and adds
the coefficient differences in the original weighted slots. -/
def spatialRelativeSection
    (S : SpatialStripTube I (M := M) δ planes)
    (background : Point →ᵇ Z) (U : Set Z) (hU : IsOpen U) (rParam : Λ)
    (G : Λ × (Z × E) → E →L[ℝ] E) (F : Λ × (Z × E) → E)
    (hG : ContDiffOn ℝ ∞ G (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
    (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
    (L : ℝ) (q : W × Λ) : Y := by
  exact relativeJetSection
    (fiberFeatureBackground (V := E) background)
    (fiberFeatureReader (Z := Z) S.fullBoundedValue)
    (S.spatialSection background U hU (fun x ↦ G (rParam, x)) (fun x ↦ F (rParam, x))
      (contDiffOn_coeff_freeze rParam hG) (contDiffOn_coeff_freeze rParam hF))
    (stripRawDt δ planes 4) ((memLp_relativeWindowWeight δ L).toLp _)
    (relativeCoefficientSubtract rParam G) (relativeValueCoefficient rParam F)
    (univ ×ˢ (U ×ˢ ball (0 : E) S.radius))
    (contDiffOn_relativeCoefficientSubtract rParam hG).continuousOn
    (contDiffOn_relativeValueCoefficient rParam hF).continuousOn q

variable (S : SpatialStripTube I (M := M) δ planes) (background : Point →ᵇ Z)
  (U : Set Z) (hU : IsOpen U) (rParam : Λ)

variable (G : Λ × (Z × E) → E →L[ℝ] E) (F : Λ × (Z × E) → E)
  (hG : ContDiffOn ℝ ∞ G (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
  (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))

private theorem spatialRelativeFeature_range {b : W} (hb : b ∈ S.region)
    (hbackground : background ∈ boundedCompositionDomain U) (param : Λ) :
    let K := ({param} : Set Λ) ×ˢ closure (range ((fiberFeatureBackground (V := E) background) + (fiberFeatureReader (Z := Z) S.fullBoundedValue) b))
    IsCompact K ∧ K ⊆ (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)) ∧ range (relativeJetFeatures (fiberFeatureBackground (V := E) background) (fiberFeatureReader (Z := Z) S.fullBoundedValue) (b, param)) ⊆ K := by
  have hdom := S.spatialFeatures_mem_domain background U hbackground hb
  refine ⟨isCompact_singleton.prod ((fiberFeatureBackground (V := E) background) + (fiberFeatureReader (Z := Z) S.fullBoundedValue) b).isBounded_range.isCompact_closure,
    fun z hz ↦ ⟨mem_univ z.1, hdom hz.2⟩, ?_⟩
  rintro _ ⟨z, rfl⟩
  exact ⟨mem_singleton _, subset_closure (mem_range_self z)⟩

/-- Smoothness holds jointly on the completed chart region, in the Banach norm
of the true global parameter. -/
theorem spatialRelativeSection_contDiffOn (L : ℝ) (hbackground : background ∈ boundedCompositionDomain U) :
    ContDiffOn ℝ ∞ (S.spatialRelativeSection background U hU rParam G F hG hF L)
      (S.region ×ˢ (univ : Set Λ)) := by
  intro q hq
  have hc := S.spatialRelativeFeature_range background U hq.1 hbackground q.2
  have hb := S.spatialSection_smooth background U hU (fun x ↦ G (rParam, x)) (fun x ↦ F (rParam, x))
    (contDiffOn_coeff_freeze rParam hG) (contDiffOn_coeff_freeze rParam hF) hbackground
  have hbase : ContDiffAt ℝ ∞ (S.spatialSection background U hU (fun x ↦ G (rParam, x)) (fun x ↦ F (rParam, x))
      (contDiffOn_coeff_freeze rParam hG) (contDiffOn_coeff_freeze rParam hF)) q.1 := hb.contDiffAt (S.region_isOpen.mem_nhds hq.1)
  exact (contDiffAt_relativeJetSection (fiberFeatureBackground (V := E) background) (fiberFeatureReader (Z := Z) S.fullBoundedValue) (stripRawDt δ planes 4) ((memLp_relativeWindowWeight δ L).toLp _) (isOpen_univ.prod (hU.prod isOpen_ball))
    (contDiffOn_relativeCoefficientSubtract rParam hG) (contDiffOn_relativeValueCoefficient rParam hF) q hbase hc.1 hc.2.1 hc.2.2).contDiffWithinAt

/-- The reference slice has the identical completed fixed-parameter section. -/
theorem spatialRelativeSection_reference (L : ℝ) (hbackground : background ∈ boundedCompositionDomain U)
    (b : W) (hb : b ∈ S.region) :
    S.spatialRelativeSection background U hU rParam G F hG hF L (b, rParam) = (S.spatialSection background U hU (fun x ↦ G (rParam, x)) (fun x ↦ F (rParam, x))
      (contDiffOn_coeff_freeze rParam hG) (contDiffOn_coeff_freeze rParam hF)) b := by
  have hc := S.spatialRelativeFeature_range background U hb hbackground rParam
  apply Lp.ext
  filter_upwards [relativeJetSection_ae (fiberFeatureBackground (V := E) background) (fiberFeatureReader (Z := Z) S.fullBoundedValue) (S.spatialSection background U hU (fun x ↦ G (rParam, x)) (fun x ↦ F (rParam, x))
      (contDiffOn_coeff_freeze rParam hG) (contDiffOn_coeff_freeze rParam hF)) (stripRawDt δ planes 4) ((memLp_relativeWindowWeight δ L).toLp _) (relativeCoefficientSubtract rParam G) (relativeValueCoefficient rParam F) (univ ×ˢ (U ×ˢ ball (0 : E) S.radius))
    (contDiffOn_relativeCoefficientSubtract rParam hG).continuousOn (contDiffOn_relativeValueCoefficient rParam hF).continuousOn (b, rParam) hc.1 hc.2.1 hc.2.2] with z hz
  unfold spatialRelativeSection
  simpa only [relativeCoefficientSubtract, relativeValueCoefficient,
    sub_self, zero_apply, ContinuousLinearMap.smulRight_apply, smul_zero, add_zero] using hz

/-- In the reference slice the state derivative is the original native operator. -/
theorem spatialRelativeSection_state_at_center (L : ℝ) (hbackground : background ∈ boundedCompositionDomain U) :
    HasFDerivAt (fun b ↦ S.spatialRelativeSection background U hU rParam G F hG hF L (b, rParam))
      (S.spatialLinearization background U hU (fun x ↦ G (rParam, x)) (fun x ↦ F (rParam, x))
        (contDiffOn_coeff_freeze rParam hG) (contDiffOn_coeff_freeze rParam hF)) 0 := by
  apply (S.spatialSection_hasFDerivAt_zero background U hU (fun x ↦ G (rParam, x)) (fun x ↦ F (rParam, x))
    (contDiffOn_coeff_freeze rParam hG) (contDiffOn_coeff_freeze rParam hF) hbackground).congr_of_eventuallyEq
  filter_upwards [S.region_isOpen.mem_nhds S.zero_mem_region] with b hb
  exact S.spatialRelativeSection_reference background U hU rParam G F hG hF L hbackground b hb

/-- The new nonlinear equation on a smooth displacement is the actual full
relative weighted residual, once the frozen tails make the fixed cutoff exact. -/
theorem spatialRelativeSection_smoothCore (L : ℝ)
    (hbackground : background ∈ boundedCompositionDomain U)
    (hzero : ∀ z ∈ closedStrip, F (rParam, background z, 0) = 0)
    (ξ : Point → E) (b : W) (hb : b ∈ S.region) (param : Λ)
    (hξ : ContDiffOn ℝ ∞ ξ closedStrip)
    (hjet : (b.val : Point → E × E × E) =ᵐ[ν] stripJet δ ξ)
    (hfreeze : ∀ z ∈ openStrip, L ≤ |z.1| →
      F (param, background z, ξ z) = F (rParam, background z, ξ z)) :
    S.spatialRelativeSection background U hU rParam G F hG hF L (b, param) =ᵐ[ν] fun z ↦
      Real.exp (δ * |z.1|) •
        (fderivWithin ℝ ξ closedStrip z (1, 0) +
          G (param, background z, ξ z) (fderivWithin ℝ ξ closedStrip z (0, 1)) +
          F (param, background z, ξ z)) := by
  have hc := S.spatialRelativeFeature_range background U hb hbackground param
  have hbase := S.spatialSection_smoothCore background U hU (fun x ↦ G (rParam, x)) (fun x ↦ F (rParam, x))
    (contDiffOn_coeff_freeze rParam hG) (contDiffOn_coeff_freeze rParam hF)
    hbackground hzero ξ b hb hξ hjet
  have hc' := relativeJetSection_ae (fiberFeatureBackground (V := E) background) (fiberFeatureReader (Z := Z) S.fullBoundedValue) (S.spatialSection background U hU (fun x ↦ G (rParam, x)) (fun x ↦ F (rParam, x))
      (contDiffOn_coeff_freeze rParam hG) (contDiffOn_coeff_freeze rParam hF)) (stripRawDt δ planes 4) ((memLp_relativeWindowWeight δ L).toLp _) (relativeCoefficientSubtract rParam G) (relativeValueCoefficient rParam F) (univ ×ˢ (U ×ˢ ball (0 : E) S.radius))
    (contDiffOn_relativeCoefficientSubtract rParam hG).continuousOn (contDiffOn_relativeValueCoefficient rParam hF).continuousOn (b, param) hc.1 hc.2.1 hc.2.2
  filter_upwards [hc', hbase, stripRawDt_ae δ planes 4 b, hjet,
    (memLp_relativeWindowWeight δ L).coeFn_toLp,
    ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hb₀ hdt hj hw hzS
  have hzC : z ∈ closedStrip := Ioo_subset_Icc_self hzS
  rw [show S.spatialRelativeSection background U hU rParam G F hG hF L (b, param) z = _ from hz,
    hb₀, hdt, hj, hw]
  simp only [fiberFeatureBackground_apply, fiberFeatureReader_apply, Prod.mk_add_mk,
    add_zero, zero_add, S.fullBoundedValue_smooth ξ b hξ hjet hzC, stripJet,
    Prod.smul_snd, relativeCoefficientSubtract, relativeValueCoefficient, sub_apply,
    ContinuousLinearMap.smulRight_apply, ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply,
    map_smul]
  have hfz : relativeWindowCutoff L z • (F (param, background z, ξ z) - F (rParam, background z, ξ z)) =
      F (param, background z, ξ z) - F (rParam, background z, ξ z) := by
    rcases le_total |z.1| L with h | h
    · rw [relativeWindowCutoff_eq_one h, one_smul]
    · rw [hfreeze z hzS h, sub_self, smul_zero]
  rw [mul_smul, hfz]
  simp only [smul_add, smul_sub]
  abel

/-- At the zero displacement the parameter derivative is precisely the derivative
of the actual unfactored background residual on the fixed weighted window. -/
theorem spatialRelativeSection_parameter_at_center (L : ℝ)
    (hbackground : background ∈ boundedCompositionDomain U) :
    ∃ dParam : Λ →L[ℝ] Y,
      HasFDerivAt (fun param ↦ S.spatialRelativeSection background U hU rParam G F hG hF L (0, param))
        dParam rParam ∧ ∀ a : Λ, dParam a =ᵐ[ν] fun z ↦
          (Real.exp (δ * |z.1|) * relativeWindowCutoff L z) •
            fderiv ℝ (fun param ↦ F (param, background z, 0)) rParam a := by
  have hc := S.spatialRelativeFeature_range background U S.zero_mem_region hbackground rParam
  obtain ⟨dParam, hdParam, hAE⟩ := exists_hasFDerivAt_relativeJetSection_parameter (fiberFeatureBackground (V := E) background) (fiberFeatureReader (Z := Z) S.fullBoundedValue) (S.spatialSection background U hU (fun x ↦ G (rParam, x)) (fun x ↦ F (rParam, x))
      (contDiffOn_coeff_freeze rParam hG) (contDiffOn_coeff_freeze rParam hF)) (stripRawDt δ planes 4) ((memLp_relativeWindowWeight δ L).toLp _)
    (isOpen_univ.prod (hU.prod isOpen_ball)) (contDiffOn_relativeCoefficientSubtract rParam hG) (contDiffOn_relativeValueCoefficient rParam hF) 0 rParam hc.1 hc.2.1 hc.2.2
  refine ⟨dParam, hdParam, fun a ↦ ?_⟩
  filter_upwards [hAE a, (memLp_relativeWindowWeight δ L).coeFn_toLp, Lp.coeFn_zero E 4 ν] with z hz hw hz₀
  have hdt : (stripRawDt δ planes 4) 0 z = 0 :=
    (congrArg (fun f : Y ↦ f z) (_root_.map_zero (stripRawDt δ planes 4))).trans hz₀
  rw [hz, hdt, hw]
  have hread : (fiberFeatureReader (Z := Z) S.fullBoundedValue) 0 z = 0 := by
    rw [_root_.map_zero]
    rfl
  rw [hread, add_zero, fiberFeatureBackground_apply]
  simp only [_root_.map_zero, zero_add]
  let x : Z × E := (background z, 0)
  let w := Real.exp (δ * |z.1|) * relativeWindowCutoff L z
  have hx : (rParam, x) ∈ (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)) := ⟨mem_univ _, hbackground (subset_closure (mem_range_self z)),
    mem_ball_self S.radius_pos⟩
  have hmem := (isOpen_univ.prod (hU.prod isOpen_ball)).mem_nhds hx
  have hCdiff := ((contDiffOn_relativeValueCoefficient rParam hF).contDiffAt hmem).differentiableAt (by simp)
  have hFdiff := (hF.contDiffAt hmem).differentiableAt (by simp)
  have htr : HasFDerivAt (fun param : Λ ↦ (param, x)) (ContinuousLinearMap.inl ℝ Λ (Z × E)) rParam :=
    (hasFDerivAt_id rParam).prodMk (hasFDerivAt_const x rParam)
  let ev := ContinuousLinearMap.apply ℝ E w
  have hl := ev.hasFDerivAt.comp rParam (hCdiff.hasFDerivAt.comp rParam htr)
  have hr : HasFDerivAt (fun param ↦ relativeValueCoefficient rParam F (param, x) w)
      (w • fderiv ℝ (fun param ↦ F (param, x)) rParam) rParam := by
    have hF' : DifferentiableAt ℝ (fun param ↦ F (param, x)) rParam :=
      hFdiff.comp rParam htr.differentiableAt
    convert ((hF'.hasFDerivAt.sub_const (F (rParam, x))).const_smul w) using 1
    funext param
    simp only [relativeValueCoefficient, relativeCoefficientSubtract, ContinuousLinearMap.smulRight_apply,
      ContinuousLinearMap.one_def, ContinuousLinearMap.id_apply, Pi.smul_apply]
  exact DFunLike.congr_fun (hl.unique hr) a

/-- Universal freezing removes the cutoff from the exact parameter derivative
on the whole open strip. -/
theorem spatialRelativeSection_parameter_at_center_uncut (L : ℝ)
    (hbackground : background ∈ boundedCompositionDomain U)
    (hfreeze : ∀ z ∈ openStrip, L ≤ |z.1| → ∀ param : Λ,
      F (param, background z, 0) = F (rParam, background z, 0)) :
    ∃ dParam : Λ →L[ℝ] Y,
      HasFDerivAt (fun param ↦ S.spatialRelativeSection background U hU rParam G F hG hF L (0, param))
        dParam rParam ∧ ∀ a : Λ, dParam a =ᵐ[ν] fun z ↦
          Real.exp (δ * |z.1|) • fderiv ℝ (fun param ↦ F (param, background z, 0)) rParam a := by
  obtain ⟨dParam, hd, he⟩ :=
    S.spatialRelativeSection_parameter_at_center background U hU rParam G F hG hF L hbackground
  refine ⟨dParam, hd, fun a ↦ ?_⟩
  filter_upwards [he a, ae_restrict_mem (isOpen_Ioo.preimage continuous_snd).measurableSet] with z hz hzS
  rw [hz]
  rcases le_total |z.1| L with h | h
  · rw [relativeWindowCutoff_eq_one h, mul_one]
  · rw [show (fun param ↦ F (param, background z, 0)) = Function.const Λ (F (rParam, background z, 0))
      from funext (hfreeze z hzS h), fderiv_const]
    simp

end JainFirst.NativeInterface.V2.SpatialStripTube
