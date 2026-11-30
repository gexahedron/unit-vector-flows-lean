module

public import JainFirst.NativeInterface.PolygonValueTubeVertical
import all JainFirst.NativeInterface.PolygonValueTube

/-! The actual polygon frame remains the inverse vertical derivative
when read through the geometric tube and a certified fibre value. -/

public noncomputable section

open Manifold Metric
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.PolygonValueTube

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {n : ℕ} {d : Domain n} {S : SobolevData} {F : Fin (n + 1) → ℂ → Submodule ℝ E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : PolygonValueTube (I := I) (M := M) d S F p)

theorem exists_trueFrame_of_tube_eq {f : ℂ × E → M} (hf : T.tube = f)
    (v : PolygonW1p S d F p) (w : ℂ) {x : E} (hx : T.valueAt v w = x)
    (hv : x ∈ ball (0 : E) T.radius) :
    ∃ e : E ≃L[ℝ] TangentSpace I (f (w,x)),
      e.toContinuousLinearMap = mfderiv 𝓘(ℝ, E) I (fun a ↦ f (w,a)) x ∧
      ∀ k : E, e.symm ((tangentSpaceCastModel I (f (w,x))).symm k) =
        T.frame v w ((tangentSpaceCastModel I (T.map v w)).symm k) := by
  subst f x
  exact ⟨T.vertical w _ hv, T.vertical_eq w _ hv, fun k ↦
    (DFunLike.congr_fun (T.frame_eq (v := v) (w := w) hv) _).symm⟩

end JainFirst.NativeInterface.PolygonValueTube
