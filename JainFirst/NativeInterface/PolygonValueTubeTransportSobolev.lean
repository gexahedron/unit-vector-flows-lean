module

public import JainFirst.NativeInterface.PolygonValueTubeTransportFrame
public import JainFirst.NativeInterface.V2.Sobolev
import JainFirst.Floer.V4.Cards.NodesDomains
import all JainFirst.NativeInterface.PolygonValueTubeTransportFrame

/-! The actual bundle frame retains its Sobolev realization after pulling
the same map back along inverse source transports. -/

public noncomputable section

open Filter Function Manifold Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.PolygonValueTube

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M} {n : ℕ} {d : Domain n} {S : SobolevData}
  {F : Fin (n+1) → ℂ → Submodule ℝ E} {p : ℝ≥0∞} [Fact (1 ≤ p)]
  (T : PolygonValueTube (I := I) (M := M) d S F p)

theorem transported_sobolevRealization
    (Q : Perturbation (form := form) d) {δ gap : ℝ}
    (branes : Fin (n+1) → V2.BraneData I M)
    (v : PolygonW1p S d F p) {τ σ : ℂ → ℂ} (hInv : LeftInvOn σ τ d.surface)
    (h : V2.SobolevRealization Q S δ gap p branes (T.map v) (T.frame v) F) :
    V2.SobolevRealization Q S δ gap p branes ((T.map v ∘ σ) ∘ τ)
      (T.transportedFrame v τ σ) F := by
  obtain ⟨hp,hGap,hValid,hCyl,hBoundary,hMap,hNorm,hSmooth⟩ := h
  let N := (T.map v ∘ σ) ∘ τ
  have hEq : EqOn N (T.map v) d.surface := T.transportedMap_pullback_eqOn v hInv
  refine ⟨hp,hGap,hValid,hCyl,?_,hMap.congr hEq,?_,?_⟩
  · intro i w hw k
    have hw₀ : w ∈ d.surface := (d.side_subset_surface i hw)
    change T.transportedFrame v τ σ w k ∈ F i w ↔ (branes i).TangentAt (N w) k
    rw [T.transportedFrame_apply]
    change T.frame v w (k : E) ∈ F i w ↔ (branes i).TangentAt (N w) (k : E)
    rw [hEq hw₀]
    exact hBoundary i w hw (k : E)
  · obtain ⟨C,hC,hBounds⟩ := hNorm
    refine ⟨C,hC,?_⟩
    intro w hw k
    let f : E ≃L[ℝ] E := T.transportedFrame v τ σ w
    let g : E ≃L[ℝ] E := T.frame v w
    let k₀ : E := k
    have hF : f k₀ = g k₀ := T.transportedFrame_apply v τ σ w k
    change ‖f k₀‖ ≤ C * ‖k₀‖ ∧ ‖k₀‖ ≤ C * ‖f k₀‖
    rw [hF]
    exact hBounds w hw k₀
  · intro ξ hξ
    apply (hSmooth ξ hξ).congr
    intro w hw
    apply Bundle.TotalSpace.ext
    · exact hEq hw
    · have hF : ((T.transportedFrame v τ σ w).symm (ξ w) : E) =
          ((T.frame v w).symm (ξ w) : E) := by
        unfold transportedFrame
        rfl
      exact heq_of_eq hF

end JainFirst.NativeInterface.PolygonValueTube
