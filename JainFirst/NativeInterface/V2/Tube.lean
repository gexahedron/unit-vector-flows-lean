module

public import JainFirst.NativeInterface.V2.Sobolev

/-!
# Completed nonlinear coordinate realization

Pointwise directional derivatives alone do not identify a completed nonlinear chart.
This predicate requires the actual coordinate in the declared jet completion, its
continuous Sobolev value extension, and one jointly smooth fibrewise injective tube.
Every smooth core coordinate is a literal raw jet. Thus the geometric residual and
its completed derivative cannot be replaced by unrelated operators while keeping only
pointwise first variations. This is a realization target, not a tube-existence theorem.
The generic helper is used with the literal native jet inclusions, never a free space.
-/

@[expose] public noncomputable section

open Function MeasureTheory Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.V2

variable {E H M B W P : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [NormedAddCommGroup B] [NormedSpace ℝ B]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  [NormedAddCommGroup P] [NormedSpace ℝ P]

/-- Actual completed map coordinates and a jointly smooth nonlinear fibre chart. -/
def TubularChartRealization (surface : Set ℂ) (measure : Measure ℂ) (p : ℝ≥0∞)
    [Fact (1 ≤ p)] (rawJet : (ℂ → E) → ℂ → E × E × E)
    (coordinates : B →L[ℝ] W) (jets : W →L[ℝ] Lp (E × E × E) p measure)
    (parameter : B → P) (U core : Set B) (map : B → ℂ → M) : Prop :=
  ∃ (value : W →L[ℝ] C(surface, E)) (tube : P × ℂ × E → M) (r : ℝ),
    0 < r ∧
    (∀ (ξ : ℂ → E) (v : W), ContDiffOn ℝ ∞ ξ surface →
      (jets v : ℂ → E × E × E) =ᵐ[measure] rawJet ξ →
      ∀ w : surface, value v w = ξ w) ∧
    (∀ b ∈ core, ∃ ξ : ℂ → E, ContDiffOn ℝ ∞ ξ surface ∧
      (jets (coordinates b) : ℂ → E × E × E) =ᵐ[measure] rawJet ξ) ∧
    ContMDiffOn 𝓘(ℝ, P × ℂ × E) I ∞ tube
      {q | (∃ b ∈ U, parameter b = q.1) ∧ q.2.1 ∈ surface ∧ ‖q.2.2‖ < r} ∧
    (∀ b ∈ U, ∀ w : surface,
      ‖value (coordinates b) w‖ < r ∧
      map b w = tube (parameter b, w, value (coordinates b) w)) ∧
    ∀ b ∈ U, ∀ w ∈ surface,
      InjOn (fun v : E ↦ tube (parameter b, w, v)) (Metric.ball 0 r)

end JainFirst.NativeInterface.V2
