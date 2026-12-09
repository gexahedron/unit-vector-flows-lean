module

public import JainFirst.NativeInterface.PolygonValueTube

/-! Transport of the actual vertical frame under identification of the
native tube function with its geometric formula. -/

public noncomputable section

open Manifold Metric
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.PolygonValueTube

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {n : ℕ} {d : Domain n} {S : SobolevData} {F : Fin (n + 1) → ℂ → Submodule ℝ E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : PolygonValueTube (I := I) (M := M) d S F p)

theorem exists_vertical_of_tube_eq {f : ℂ × E → M} (hf : T.tube = f)
    (w : ℂ) (v : E) (hv : v ∈ ball (0 : E) T.radius) :
    ∃ e : E ≃L[ℝ] TangentSpace I (f (w,v)),
      e.toContinuousLinearMap = mfderiv 𝓘(ℝ, E) I (fun a ↦ f (w,a)) v := by
  subst f
  exact ⟨T.vertical w v hv, T.vertical_eq w v hv⟩

end JainFirst.NativeInterface.PolygonValueTube
