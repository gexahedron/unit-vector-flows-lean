module

public import JainFirst.NativeInterface.PolygonValueTubeTransportFrame

/-! Read the actual transported inverse frame in the common tangent model. -/

public noncomputable section

open Filter Manifold Metric
open scoped ENNReal Manifold

namespace JainFirst.NativeInterface.PolygonValueTube

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {n : ℕ} {d : Domain n} {S : SobolevData} {F : Fin (n+1) → ℂ → Submodule ℝ E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : PolygonValueTube (I := I) (M := M) d S F p)

theorem transportedFrame_apply_of_tube_eq {f : ℂ × E → M} (hf : T.tube = f)
    (v : PolygonW1p S d F p) (τ σ : ℂ → ℂ) (w : ℂ)
    {x : E} (hx : T.valueAt v w = x) (hv : x ∈ ball (0 : E) T.radius)
    (e : E ≃L[ℝ] E)
    (he : e.toContinuousLinearMap =
      (mfderiv 𝓘(ℝ,E) I (fun a ↦ f (w,a)) x : E →L[ℝ] E)) (k : E) :
    (T.transportedFrame v τ σ w : E ≃L[ℝ] E) k = e.symm k := by
  obtain ⟨e₀,he₀,hRead⟩ := T.exists_trueFrame_of_tube_eq hf v w hx hv
  let E₀ : E ≃L[ℝ] E := e₀
  let M₀ : E →L[ℝ] E := mfderiv 𝓘(ℝ,E) I (fun a ↦ f (w,a)) x
  have h₀ : E₀.toContinuousLinearMap = M₀ := he₀
  have hE : E₀ = e := ContinuousLinearEquiv.ext (funext fun a : E ↦
    congrArg (fun g : E →L[ℝ] E ↦ g a) (h₀.trans he.symm))
  calc
    (T.transportedFrame v τ σ w : E ≃L[ℝ] E) k = (T.frame v w : E ≃L[ℝ] E) k :=
      T.transportedFrame_apply v τ σ w k
    _ = E₀.symm k := (hRead k).symm
    _ = e.symm k := congrArg (fun g : E ≃L[ℝ] E ↦ g.symm k) hE

end JainFirst.NativeInterface.PolygonValueTube
