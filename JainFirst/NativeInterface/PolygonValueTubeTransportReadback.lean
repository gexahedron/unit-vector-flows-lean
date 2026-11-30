module

public import JainFirst.NativeInterface.PolygonValueTube
import all JainFirst.NativeInterface.PolygonValueTube

/-! The completed value reader and smooth tube map agree after the same
inverse source transport. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.PolygonValueTube

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {n : ℕ} {d : Domain n} {S : SobolevData} {F : Fin (n+1) → ℂ → Submodule ℝ E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : PolygonValueTube (I := I) (M := M) d S F p)

theorem transportedMap_smoothValue_eqOn
    {f : ℂ × E → M} (hTube : T.tube = f) {s : Set ℂ} {σ : ℂ → ℂ}
    (hσ : ContDiffOn ℝ ∞ σ s) (hMaps : MapsTo σ s d.surface)
    (v : PolygonW1p S d F p) (ξ : ℂ → E) (hξ : ContDiffOn ℝ ∞ ξ d.surface)
    (hRaw : (v.val : ℂ → E × E × E) =ᵐ[S.measure] weightedJet S d ξ) :
    ContMDiffOn 𝓘(ℝ,ℂ) I ∞ (T.map v ∘ σ) s ∧
      EqOn (T.map v ∘ σ) (fun z ↦ f (σ z,ξ (σ z))) s := by
  refine ⟨(T.contMDiffOn_map_of_smooth_value v ξ hξ hRaw).comp hσ.contMDiffOn hMaps,?_⟩
  intro z hz
  rw [Function.comp_apply,map,T.valueAt_eq (hMaps hz),
    T.read_realizes ξ v hξ hRaw ⟨σ z,hMaps hz⟩,hTube]

end JainFirst.NativeInterface.PolygonValueTube
