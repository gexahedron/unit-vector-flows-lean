module

public import JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
public import JainFirst.Floer.V4.PairExistence.StationaryStripTrace
import all JainFirst.Floer.V4.PairExistence.SpatialStripTube
import all JainFirst.Floer.V4.PairExistence.SpatialStripNonlinearSection
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.Sobolev

/-!
# Full-state charts of spatial strip tubes

This assembles the same literal tubular, trace, equation and tangent
requirements used for stationary charts. The moving geometric tube supplies
its actual coefficient identity, curved boundary planes and frame bounds.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold BoundedContinuousFunction

namespace JainFirst.NativeInterface.V2.SpatialStripTube

open Floer JainFirst.Analysis

set_option backward.isDefEq.respectTransparency false

variable {E H M Z : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z] [ProperSpace Z]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (T : SpatialStripTube I (M := M) δ planes)
  (background : BoundedContinuousFunction (ℝ × ℝ) Z) (U : Set Z) (hU : IsOpen U)
  (G : Z × E → E →L[ℝ] E) (F : Z × E → E)
  (hG : ContDiffOn ℝ ∞ G (U ×ˢ ball 0 T.radius))
  (hF : ContDiffOn ℝ ∞ F (U ×ˢ ball 0 T.radius))
  (A : PairData (form := form)) {L₀ L₁ : Set M} (input output : Chord A L₀ L₁)

/-- Actual compactified maps and the actual completed spatial equation. -/
def spatialSectionChart : StripSectionChart A input output 4 δ where
  planes := planes
  region := T.region
  core := T.core
  map := T.map
  frame := T.frame
  sectionMap := T.spatialSection background U hU G F hG hF

/-- The complete full-state realization, with no replacement of the actual
map, residual, derivative, weighted trace or tube requirements. -/
theorem spatialSectionChart_realized_of_residual (lower upper : BraneData I M)
    (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁) (hδ : 0 < δ)
    (hbackground : background ∈ boundedCompositionDomain U)
    (hResidual : ∀ b ∈ T.core,
      (T.spatialSection background U hU G F hG hF b : ℝ × ℝ → E) =ᵐ[volume.restrict openStrip]
        fun w ↦ Real.exp (δ * |w.1|) • T.frame b w (stripResidual A (T.map b) w))
    (hlower : ∀ b ∈ T.core, ∀ s v,
      (T.frame b (s, 0) v ∈ planes false s ↔ lower.TangentAt (stripMap (T.map b) (s, 0)) v))
    (hupper : ∀ b ∈ T.core, ∀ s v,
      (T.frame b (s, 1) v ∈ planes true s ↔ upper.TangentAt (stripMap (T.map b) (s, 1)) v))
    (hNorm : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ T.region, ∀ w ∈ closedStrip, ∀ v,
      ‖T.frame b w v‖ ≤ C * ‖tangentSpaceCastModel I (stripMap (T.map b) w) v‖ ∧
        ‖tangentSpaceCastModel I (stripMap (T.map b) w) v‖ ≤ C * ‖T.frame b w v‖) :
    (T.spatialSectionChart background U hU G F hG hF A input output).SectionRealized
      A input output lower upper := by
  refine ⟨hL₀, hL₁, ?_, hδ, T.region_isOpen, T.core_subset_region,
    T.region_subset_closure_core, T.spatialSection_smooth background U hU G F hG hF hbackground,
    ⟨stripComplexJets, stripComplexJets_ae_eq, T.tubularChartRealization⟩,
    ?_, hlower, hupper, strip_growing_trace_acceptance δ planes hδ.le, ?_, hNorm⟩
  · norm_num [AdmissibleExponent]
  · intro b hb
    exact ⟨T.map_smooth_on_core hb, hResidual b hb⟩
  · intro b hb ξ v hξ hjet w hw
    exact T.hasMFDerivAt_map_variation (T.core_subset_region hb) ξ v hξ hjet w hw

/-- The geometric coefficient identity supplies the exact residual clause on
the whole dense smooth core, with the reference CR equation used only at zero. -/
theorem spatialSectionChart_realized (lower upper : BraneData I M)
    (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁) (hδ : 0 < δ)
    (hbackground : background ∈ boundedCompositionDomain U)
    (hzero : ∀ z ∈ closedStrip, F (background z, 0) = 0)
    (hGeometry : ∀ b ∈ T.core, ∀ (ξ : ℝ × ℝ → E),
      ContDiffOn ℝ ∞ ξ closedStrip →
      (b.val : ℝ × ℝ → E × E × E) =ᵐ[volume.restrict openStrip] stripJet δ ξ →
      ∀ w ∈ openStrip, T.frame b w (stripResidual A (T.map b) w) =
        fderivWithin ℝ ξ closedStrip w (1, 0) +
          G (background w, ξ w) (fderivWithin ℝ ξ closedStrip w (0, 1)) + F (background w, ξ w))
    (hlower : ∀ b ∈ T.core, ∀ s v,
      (T.frame b (s, 0) v ∈ planes false s ↔ lower.TangentAt (stripMap (T.map b) (s, 0)) v))
    (hupper : ∀ b ∈ T.core, ∀ s v,
      (T.frame b (s, 1) v ∈ planes true s ↔ upper.TangentAt (stripMap (T.map b) (s, 1)) v))
    (hNorm : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ T.region, ∀ w ∈ closedStrip, ∀ v,
      ‖T.frame b w v‖ ≤ C * ‖tangentSpaceCastModel I (stripMap (T.map b) w) v‖ ∧
        ‖tangentSpaceCastModel I (stripMap (T.map b) w) v‖ ≤ C * ‖T.frame b w v‖) :
    (T.spatialSectionChart background U hU G F hG hF A input output).SectionRealized
      A input output lower upper := by
  apply T.spatialSectionChart_realized_of_residual background U hU G F hG hF A input output
    lower upper hL₀ hL₁ hδ hbackground ?_ hlower hupper hNorm
  intro b hb
  obtain ⟨ξ, hξ, hjet⟩ := T.core_realized hb
  have hs := T.spatialSection_smoothCore background U hU G F hG hF hbackground hzero
    ξ b (T.core_subset_region hb) hξ hjet
  have hopen : MeasurableSet openStrip := (isOpen_Ioo.preimage continuous_snd).measurableSet
  filter_upwards [hs, ae_restrict_mem hopen] with w hw hmem
  exact hw.trans (congrArg (Real.exp (δ * |w.1|) • ·) (hGeometry b hb ξ hξ hjet w hmem).symm)

end JainFirst.NativeInterface.V2.SpatialStripTube
