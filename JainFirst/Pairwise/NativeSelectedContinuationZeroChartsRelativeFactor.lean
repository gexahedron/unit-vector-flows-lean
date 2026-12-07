module

public import JainFirst.Pairwise.NativeSelectedContinuationZeroChartsRelativeTopology
public import JainFirst.Native.SpatialRelativeSection
public import JainFirst.Floer.V4.PairExistence.SpatialStripCoefficientOperator
import all JainFirst.Native.SpatialRelativeSection
import all JainFirst.Analysis.RelativeCoefficientSubtract
import all JainFirst.Analysis.RelativeJetSection
import all JainFirst.Native.BlockF2ClosedCore

/-! Exact value/parameter factorization of the published relative section.
The family parameter is retained in both operators and the affine forcing. -/

@[expose] public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped BoundedContinuousFunction ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer Floer.V4 JainFirst.Analysis JainFirst.Native.StripAnalysis
open JainFirst.Native.Slice.Block (stripRawDt)
open JainFirst.Pairwise.NativeSelectedContinuationZeroCharts

set_option backward.isDefEq.respectTransparency false
set_option autoImplicit false
set_option maxHeartbeats 4200000

variable {E H M Z Λ : Type}
  [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [NormedAddCommGroup Λ] [NormedSpace ℝ Λ]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [MetricSpace M] [ChartedSpace H M]
  {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩
local notation "Point" => (ℝ × ℝ)
local notation "Values" => (Point →ᵇ E)
local notation "ν" => (volume.restrict openStrip : Measure Point)
local notation "W" => StripW1p δ planes 4
local notation "Y" => StripLp (E := E) 4

variable (S : SpatialStripTube I (M := M) δ planes) (background : Point →ᵇ Z)
  (U : Set Z) (hU : IsOpen U) (a₀ : Λ)
  (G : Λ × (Z × E) → E →L[ℝ] E) (F : Λ × (Z × E) → E)
  (hG : ContDiffOn ℝ ∞ G (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))
  (hF : ContDiffOn ℝ ∞ F (univ ×ˢ (U ×ˢ ball (0 : E) S.radius)))

local notation "Ω" => Set.prod (ball (0 : Values) S.radius) (univ : Set Λ)
private abbrev relativeCoeffDomain (base : Set Z) (r : ℝ) : Set (Λ × (Z × E)) :=
  univ ×ˢ (base ×ˢ ball 0 r)
local notation "U₁" => relativeCoeffDomain (E := E) (Λ := Λ) U S.radius
local notation "B₀" => S.spatialValueOperator background U hU (fun x ↦ G (a₀,x)) (fun x ↦ F (a₀,x))
  (contDiffOn_coeff_freeze a₀ hG) (contDiffOn_coeff_freeze a₀ hF)
local notation "L₀" => S.spatialLinearization background U hU (fun x ↦ G (a₀,x)) (fun x ↦ F (a₀,x))
  (contDiffOn_coeff_freeze a₀ hG) (contDiffOn_coeff_freeze a₀ hF)

private def relativeObservedFeatures (q : Values × Λ) : Point →ᵇ (Λ × (Z × E)) :=
  relativeJetFeatures (fiberFeatureBackground (V := E) background)
    (fiberFeatureReader (Z := Z) (ContinuousLinearMap.id ℝ Values)) q

omit [ProperSpace E] [ProperSpace Z] in
private theorem relativeObservedFeatures_actual (q : W × Λ) :
    relativeObservedFeatures background (S.fullBoundedValue q.1,q.2) =
      relativeJetFeatures (fiberFeatureBackground (V := E) background)
        (fiberFeatureReader (Z := Z) S.fullBoundedValue) q := by
  apply BoundedContinuousFunction.ext
  intro z
  simp only [relativeObservedFeatures, relativeJetFeatures_apply, fiberFeatureReader_apply,
    ContinuousLinearMap.id_apply]

omit [ProperSpace E] [ProperSpace Z] in
private theorem relativeObservedFeatures_contDiff :
    ContDiff ℝ ∞ (relativeObservedFeatures (E := E) (Λ := Λ) background) :=
  contDiff_relativeJetFeatures _ _

private theorem relativeObservedFeatures_range
    (hBg : background ∈ boundedCompositionDomain U)
    (q : Values × Λ) (hq : q ∈ Ω) :
    ∃ K : Set (Λ × (Z × E)), IsCompact K ∧ K ⊆ U₁ ∧
      range (relativeObservedFeatures background q) ⊆ K := by
  let R := fiberFeatureReader (Z := Z) (ContinuousLinearMap.id ℝ Values)
  let χ := fiberFeatureBackground (V := E) background + R q.1
  let K := ({q.2} : Set Λ) ×ˢ closure (range χ)
  have hc : χ ∈ boundedCompositionDomain (U ×ˢ ball (0 : E) S.radius) :=
    fiberFeatures_mem_domain background (ContinuousLinearMap.id ℝ Values) hBg (mem_ball_zero_iff.mp hq.1)
  exact ⟨K, isCompact_singleton.prod χ.isBounded_range.isCompact_closure,
    fun z hz ↦ ⟨mem_univ _, hc hz.2⟩,
    fun z ⟨w, hw⟩ ↦ hw ▸ ⟨mem_singleton _, subset_closure (mem_range_self w)⟩⟩

include hU in
private theorem contDiffOn_relativeObservedComposition
    (hBg : background ∈ boundedCompositionDomain U)
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (ϕ : Λ × (Z × E) → A) (hϕ : ContDiffOn ℝ ∞ ϕ U₁) :
    ContDiffOn ℝ ∞ (fun q : Values × Λ ↦ boundedRangeComposition ϕ U₁ hϕ.continuousOn
      (relativeObservedFeatures background q)) Ω := by
  intro q hq
  obtain ⟨K, hK, hKU, hRange⟩ := S.relativeObservedFeatures_range background U hBg q hq
  have hc := contDiffAt_boundedRangeComposition_of_isCompact
    (isOpen_univ.prod (hU.prod isOpen_ball)) hϕ _ hK hKU hRange
  exact (hc.comp q (relativeObservedFeatures_contDiff background).contDiffAt).contDiffWithinAt

/-- Decompose the actual relative completion into its bounded-coefficient
operator and its compact-window affine term. This is a joint equality on
the actual weighted states, not a local replacement for the section. -/
theorem exists_relativeSection_value_factorization
    (hBg : background ∈ boundedCompositionDomain U) (n : ℝ) :
    ∃ (B : Values × Λ → W →L[ℝ] Y) (A : Values × Λ → Y),
      ContinuousOn B Ω ∧ ContinuousOn A Ω ∧ B (0,a₀) = L₀ ∧
      (∀ q : W × Λ,
        S.spatialRelativeSection background U hU a₀ G F hG hF n q =
          B (S.fullBoundedValue q.1,q.2) q.1 + A (S.fullBoundedValue q.1,q.2)) := by
  let gm := relativeCoefficientSubtract a₀ G
  let fm := relativeValueCoefficient a₀ F
  have hgm : ContDiffOn ℝ ∞ gm U₁ := contDiffOn_relativeCoefficientSubtract a₀ hG
  have hfm : ContDiffOn ℝ ∞ fm U₁ := contDiffOn_relativeValueCoefficient a₀ hF
  let g (q : Values × Λ) := boundedRangeComposition gm U₁ hgm.continuousOn
    (relativeObservedFeatures background q)
  let f (q : Values × Λ) := boundedRangeComposition fm U₁ hfm.continuousOn
    (relativeObservedFeatures background q)
  let mult := (Lp.operatorMultiplication (𝕜 := ℝ) (μ := ν) (E := E) (F := E) 4).comp
    (BoundedContinuousFunction.toLpTop (E := E →L[ℝ] E) ν ℝ)
  let B (q : Values × Λ) : W →L[ℝ] Y :=
    B₀ q.1 + (mult (g q)).comp (stripRawDt δ planes 4)
  let wt : Lp ℝ 4 ν := (memLp_relativeWindowWeight δ n).toLp _
  let A (q : Values × Λ) : Y := applyWeightedCoefficient wt (f q)
  have hg : ContDiffOn ℝ ∞ g Ω := S.contDiffOn_relativeObservedComposition background U hU hBg gm hgm
  have hf : ContDiffOn ℝ ∞ f Ω := S.contDiffOn_relativeObservedComposition background U hU hBg fm hfm
  have hbase : ContDiffOn ℝ ∞ (fun q : Values × Λ ↦ B₀ q.1) Ω :=
    (S.contDiffOn_spatialValueOperator background U hU _ _ _ _ hBg).comp
      contDiff_fst.contDiffOn (fun _ hz ↦ hz.1)
  have hB : ContDiffOn ℝ ∞ B Ω :=
    hbase.add ((mult.contDiff.comp_contDiffOn hg).clm_comp contDiffOn_const)
  have hA : ContinuousOn A Ω := (applyWeightedCoefficient wt).continuous.comp_continuousOn hf.continuousOn
  have hgz : g (0,a₀) = 0 := by
    obtain ⟨K, hK, hKU, hRange⟩ :=
      S.relativeObservedFeatures_range background U hBg (0,a₀) ⟨mem_ball_self S.radius_pos, mem_univ _⟩
    obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (hgm.continuousOn.mono hKU)
    apply BoundedContinuousFunction.ext
    intro z
    change boundedRangeComposition gm U₁ hgm.continuousOn
      (relativeObservedFeatures background (0,a₀)) z = 0
    rw [boundedRangeComposition_apply _ _ _ _ (fun w ↦ hKU (hRange (mem_range_self w)))
      ⟨C,fun w ↦ hC _ (hRange (mem_range_self w))⟩]
    simp only [relativeObservedFeatures, relativeJetFeatures_apply, gm,
      relativeCoefficientSubtract, sub_self]
  refine ⟨B, A, hB.continuousOn, hA, ?_, ?_⟩
  · simp only [B, hgz, _root_.map_zero, ContinuousLinearMap.zero_comp, add_zero]
    exact S.spatialValueOperator_zero background U hU _ _ _ _ hBg
  · intro q
    unfold spatialRelativeSection relativeJetSection
    rw [← S.relativeObservedFeatures_actual background q,
      S.spatialSection_eq_spatialValueOperator background U hU _ _ _ _ q.1]
    simp only [B, A, mult, g, f, wt, gm, fm, add_apply,
      ContinuousLinearMap.comp_apply, applyWeightedCoefficient, ContinuousLinearMap.apply_apply,
      relativeCoeffDomain]

end JainFirst.NativeInterface.V2.SpatialStripTube
