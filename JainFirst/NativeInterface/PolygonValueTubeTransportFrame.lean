module

public import JainFirst.NativeInterface.PolygonValueTubeTrueFrame

/-! The geometric tube frame pulled back from the transported native map. -/

public noncomputable section

open Filter Function Manifold Set
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.PolygonValueTube

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {n : ℕ} {d : Domain n} {S : SobolevData} {F : Fin (n+1) → ℂ → Submodule ℝ E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : PolygonValueTube (I := I) (M := M) d S F p)

theorem transportedMap_pullback_eqOn (v : PolygonW1p S d F p) {τ σ : ℂ → ℂ}
    (h : LeftInvOn σ τ d.surface) :
    EqOn ((T.map v ∘ σ) ∘ τ) (T.map v) d.surface := by
  intro w hw
  change T.map v (σ (τ w)) = T.map v w
  rw [h hw]

/-- The original inverse vertical derivative along the off-shell map in
moving coordinates, pulled back by the actual source transport. -/
def transportedFrame (v : PolygonW1p S d F p) (τ σ : ℂ → ℂ) (w : ℂ) :
    TangentSpace I ((T.map v ∘ σ) (τ w)) ≃L[ℝ] E :=
  ((tangentSpaceCastModel I ((T.map v ∘ σ) (τ w))).trans
    (tangentSpaceCastModel I (T.map v w)).symm).trans (T.frame v w)

theorem transportedFrame_apply (v : PolygonW1p S d F p) (τ σ : ℂ → ℂ) (w : ℂ)
    (k : TangentSpace I ((T.map v ∘ σ) (τ w))) :
    T.transportedFrame v τ σ w k =
      T.frame v w ((tangentSpaceCastModel I (T.map v w)).symm
        (tangentSpaceCastModel I ((T.map v ∘ σ) (τ w)) k)) := by
  simp only [transportedFrame, ContinuousLinearEquiv.trans_apply]

end JainFirst.NativeInterface.PolygonValueTube
