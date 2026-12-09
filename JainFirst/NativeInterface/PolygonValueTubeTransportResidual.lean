module

public import JainFirst.NativeInterface.PolygonValueTubeTransportReadback
public import JainFirst.NativeInterface.PolygonValueTubeTransportComparison
public import JainFirst.NativeInterface.V2.PolygonResidualGerm
public import JainFirst.NativeInterface.PolygonMeasureDensity

/-! Read the same physical weighted residual through the actual value tube
on moving sources. Both source diffeomorphisms and the image map are literal. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Metric Set TauCeti
open scoped Classical ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.PolygonValueTube

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 260000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {form : SmoothTwoForm I M}
  {n : ℕ} {d e : Domain n} {S : SobolevData} {F : Fin (n+1) → ℂ → Submodule ℝ E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : PolygonValueTube (I := I) (M := M) d S F p)

theorem transportedWeightedNativeResidual_ae
    (Q : Perturbation (form := form) e) {τ σ : ℂ → ℂ} (v : PolygonW1p S d F p)
    (hτ : MapsTo τ Floer.openDisc Floer.openDisc) {N' : ℂ → M}
    (hN : EqOn (T.map v ∘ σ) N' e.surface) :
    (fun w ↦ S.weight w • (T.frame v w : E ≃L[ℝ] E)
      (cylindricalPolygonResidual S d Q τ N' w : E)) =ᵐ[S.measure]
      fun w ↦ S.weight w • T.transportedFrame v τ σ w
        (cylindricalPolygonResidual S d Q τ (T.map v ∘ σ) w) := by
  have hOpen : ∀ᵐ w ∂S.measure, w ∈ Floer.openDisc := by
    rw [SobolevData.measure]
    exact ae_restrict_mem isOpen_ball.measurableSet
  filter_upwards [hOpen] with w hw
  have hg : T.map v ∘ σ =ᶠ[𝓝 (τ w)] N' := hN.eventuallyEq_of_mem
    (mem_of_superset (isOpen_ball.mem_nhds (hτ hw))
      (DiscBoundaryExpansion.openDisc_subset_surface e))
  let m : E := cylindricalPolygonResidual S d Q τ (T.map v ∘ σ) w
  let n₀ : E := cylindricalPolygonResidual S d Q τ N' w
  have hmn : m = n₀ :=
    cylindricalPolygonResidual_eq_of_eventuallyEq (I := I) (d := d) S Q τ hg
  let fr : E ≃L[ℝ] E := T.transportedFrame v τ σ w
  let f₀ : E ≃L[ℝ] E := T.frame v w
  have hf : fr m = f₀ m := T.transportedFrame_apply v τ σ w m
  exact congrArg (S.weight w • ·) ((congrArg (fun z : E ↦ f₀ z) hmn).symm.trans hf.symm)

theorem transportedWeightedResidual_ae
    (Q : Perturbation (form := form) e) {f : ℂ × E → M} (hTube : T.tube = f)
    {τ σ : ℂ → ℂ} (hτ : MapsTo τ Floer.openDisc Floer.openDisc)
    (hσ : ContDiffOn ℝ ∞ σ e.surface) (hσD : MapsTo σ e.surface d.surface)
    (v : PolygonW1p S d F p) (ξ : ℂ → E) (hξ : ContDiffOn ℝ ∞ ξ d.surface)
    (hRaw : (v.val : ℂ → E × E × E) =ᵐ[S.measure] weightedJet S d ξ)
    (hRadius : ∀ w ∈ d.surface, T.valueAt v w ∈ ball (0 : E) T.radius)
    {r : ℝ} (g : ℂ → ∀ x, x ∈ ball (0 : E) r → E ≃L[ℝ] E)
    (hg : ∀ w x (hx : x ∈ ball (0 : E) r), (g w x hx).toContinuousLinearMap =
      (mfderiv 𝓘(ℝ,E) I (fun y ↦ f (w,y)) x : E →L[ℝ] E))
    (hBall : ∀ w ∈ d.surface, ξ w ∈ ball (0 : E) r)
    (R : ℂ → E)
    (hR : R =ᵐ[S.measure] fun w ↦
      if hw : ξ w ∈ ball (0 : E) r then
        S.weight w • (g w (ξ w) hw).symm
          (cylindricalPolygonResidual S d Q τ (fun z ↦ f (σ z,ξ (σ z))) w : E)
      else 0) :
    ContMDiffOn 𝓘(ℝ,ℂ) I ∞ (T.map v ∘ σ) e.surface ∧
    R =ᵐ[S.measure] fun w ↦ S.weight w • T.transportedFrame v τ σ w
      (cylindricalPolygonResidual S d Q τ (T.map v ∘ σ) w) := by
  obtain ⟨hSmooth,hEq⟩ := T.transportedMap_smoothValue_eqOn hTube hσ hσD v ξ hξ hRaw
  refine ⟨hSmooth,?_⟩
  refine Filter.EventuallyEq.trans ?_ (T.transportedWeightedNativeResidual_ae Q v hτ hEq)
  have hOpen : ∀ᵐ w ∂S.measure, w ∈ Floer.openDisc := by
    rw [SobolevData.measure]
    exact ae_restrict_mem isOpen_ball.measurableSet
  filter_upwards [hOpen,hR] with w hw hRw
  have hwS := DiscBoundaryExpansion.openDisc_subset_surface d hw
  have hx : T.valueAt v w = ξ w := (T.valueAt_eq hwS v).trans (T.read_realizes ξ v hξ hRaw ⟨w,hwS⟩)
  have hv : ξ w ∈ ball (0 : E) T.radius := hx ▸ hRadius w hwS
  let n₀ : E := cylindricalPolygonResidual S d Q τ (fun z ↦ f (σ z,ξ (σ z))) w
  let f₀ : E ≃L[ℝ] E := T.frame v w
  have hG : f₀ n₀ = (g w (ξ w) (hBall w hwS)).symm n₀ :=
    (T.transportedFrame_apply v τ σ w n₀).symm.trans
      (T.transportedFrame_apply_of_tube_eq hTube v τ σ w hx hv _ (hg _ _ _) n₀)
  have hRw' : R w = S.weight w • (g w (ξ w) (hBall w hwS)).symm n₀ := by
    simpa only [dite_eq_left (hBall w hwS)] using hRw
  exact hRw'.trans (congrArg (S.weight w • ·) hG.symm)

end JainFirst.NativeInterface.PolygonValueTube
