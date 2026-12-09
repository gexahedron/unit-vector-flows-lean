module

public import JainFirst.Floer.V4.PairExistence.StationaryNonlinearSection
public import JainFirst.Floer.V4.PairExistence.StationaryStripTrace
import all JainFirst.Floer.V4.PairExistence.StationaryStripTube
import all JainFirst.Floer.V4.PairExistence.StationaryNonlinearSection
import all JainFirst.NativeInterface.V2.Strips
import all JainFirst.NativeInterface.Sobolev

/-!
# Realized full-state stationary strip charts

The completed section, actual compactified maps, native boundary planes,
genuine traces, tubular coordinates, first variation and frame norms all enter
the unchanged full-state realization predicate.
-/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold BoundedContinuousFunction

namespace JainFirst.NativeInterface.V2.StripValueTube

open Floer Floer.V4

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [ProperSpace E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {δ : ℝ} {planes : Bool → ℝ → Submodule ℝ E}

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable (T : StripValueTube I (M := M) δ planes)
  (J : SmoothAlmostComplexStructure I M)
  (ψ : PartialDiffeomorph I 𝓘(ℝ, E) M E ∞)
  (hball : closedBall (0 : E) T.radius ⊆ ψ.target)
  (A : PairData (form := form)) {L₀ L₁ : Set M} (input output : Chord A L₀ L₁)

/-- Full-state coordinates with the actual completed nonlinear equation. -/
def stationarySectionChart : StripSectionChart A input output 4 δ where
  planes := planes
  region := T.region
  core := T.core
  map := T.map
  frame := T.frame
  sectionMap := T.stationarySection J ψ hball

/-- The unchanged V2 realization for a genuine stationary coordinate tube. -/
theorem stationarySectionChart_realized_of_residual (lower upper : BraneData I M)
    (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁) (hδ : 0 < δ)
    (hResidual : ∀ b ∈ T.core,
      (T.stationarySection J ψ hball b : ℝ × ℝ → E) =ᵐ[volume.restrict openStrip]
        fun w ↦ Real.exp (δ * |w.1|) • T.frame b w (stripResidual A (T.map b) w))
    (hlower : ∀ b ∈ T.core, ∀ s v,
      (T.frame b (s, 0) v ∈ planes false s ↔ lower.TangentAt (stripMap (T.map b) (s, 0)) v))
    (hupper : ∀ b ∈ T.core, ∀ s v,
      (T.frame b (s, 1) v ∈ planes true s ↔ upper.TangentAt (stripMap (T.map b) (s, 1)) v))
    (hNorm : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ T.region, ∀ w ∈ closedStrip, ∀ v,
      ‖T.frame b w v‖ ≤ C * ‖tangentSpaceCastModel I (stripMap (T.map b) w) v‖ ∧
        ‖tangentSpaceCastModel I (stripMap (T.map b) w) v‖ ≤ C * ‖T.frame b w v‖) :
    (T.stationarySectionChart J ψ hball A input output).SectionRealized A input output
      lower upper := by
  refine ⟨hL₀, hL₁, ?_, hδ, T.region_isOpen, T.core_subset_region,
    T.region_subset_closure_core, T.stationarySection_smooth J ψ hball,
    ⟨stripComplexJets, stripComplexJets_ae_eq, T.tubularChartRealization⟩,
    ?_, hlower, hupper, strip_growing_trace_acceptance δ planes hδ.le, ?_, hNorm⟩
  · norm_num [AdmissibleExponent]
  · intro b hb
    exact ⟨T.map_smooth_on_core hb, hResidual b hb⟩
  · intro b hb ξ v hξ hjet w hw
    exact T.hasMFDerivAt_map_variation hb.1 ξ v hξ hjet w hw

/-- Zero-Hamiltonian stationary tubes satisfy the actual residual clause by the
geometric coordinate calculation. -/
theorem stationarySectionChart_realized (lower upper : BraneData I M)
    (hL₀ : lower.support = L₀) (hL₁ : upper.support = L₁) (hδ : 0 < δ)
    (hH : ∀ τ x, A.hamiltonian (τ, x) = 0)
    (hJ : ∀ τ x v, A.complexStructure.tangentEndomorphism (τ, x) v = J.toEndomorphism x v)
    (hT : ∀ q : ℝ × E, T.tube q = ψ.symm q.2)
    (hF : ∀ τ : ℝ, ∀ (q : E) (hq : q ∈ ball (0 : E) T.radius),
      (T.tube_frame τ q hq : E ≃L[ℝ] E) =
        partialChartFrame ψ (ψ.symm q)
          (ψ.toPartialEquiv.map_target (hball (ball_subset_closedBall hq))))
    (hlower : ∀ b ∈ T.core, ∀ s v,
      (T.frame b (s, 0) v ∈ planes false s ↔ lower.TangentAt (stripMap (T.map b) (s, 0)) v))
    (hupper : ∀ b ∈ T.core, ∀ s v,
      (T.frame b (s, 1) v ∈ planes true s ↔ upper.TangentAt (stripMap (T.map b) (s, 1)) v))
    (hNorm : ∃ C : ℝ, 0 < C ∧ ∀ b ∈ T.region, ∀ w ∈ closedStrip, ∀ v,
      ‖T.frame b w v‖ ≤ C * ‖tangentSpaceCastModel I (stripMap (T.map b) w) v‖ ∧
        ‖tangentSpaceCastModel I (stripMap (T.map b) w) v‖ ≤ C * ‖T.frame b w v‖) :
    (T.stationarySectionChart J ψ hball A input output).SectionRealized A input output
      lower upper :=
  T.stationarySectionChart_realized_of_residual J ψ hball A input output lower upper
    hL₀ hL₁ hδ (fun _ hb ↦ T.stationarySection_ae_residual J ψ hball hT hF A hH hJ hb)
    hlower hupper hNorm

end JainFirst.NativeInterface.V2.StripValueTube
