module

public import JainFirst.NativeInterface.PolygonValueTubeTransportFrame
import all JainFirst.NativeInterface.PolygonValueTubeTransportFrame
import all JainFirst.NativeInterface.V2.Tube

/-! The actual source transport preserves the geometric tube and its first
map variation on the original completed state space. -/

public noncomputable section

open Filter Function Manifold MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace JainFirst.NativeInterface.PolygonValueTube

set_option backward.isDefEq.respectTransparency false

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {n : ℕ} {d : Domain n} {S : SobolevData} {F : Fin (n+1) → ℂ → Submodule ℝ E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : PolygonValueTube (I := I) (M := M) d S F p)
  {P : Type} [NormedAddCommGroup P] [NormedSpace ℝ P]

local notation "W" => PolygonW1p S d F p

omit [IsManifold I ∞ M] in
/-- The transported map uses the same smooth core, interpolation and injective
tube on any smaller open domain of completed states. -/
theorem transported_tubularChartRealization
    {U : Set P} (hU : IsOpen U) {V : Set (W × P)} (hV : IsOpen V)
    (hSub : V ⊆ T.region U) (τ σ : P → ℂ → ℂ)
    (hInv : ∀ a ∈ U, LeftInvOn (σ a) (τ a) d.surface) :
    V ⊆ closure (V ∩ T.core U) ∧
    V2.TubularChartRealization (I := I) d.surface S.measure p (weightedJet S d)
      (ContinuousLinearMap.fst ℝ (↥W) P) (W).subtypeL Prod.snd V (V ∩ T.core U)
      (fun b ↦ (T.map b.1 ∘ σ b.2) ∘ τ b.2) := by
  obtain ⟨value,tube,r,hr,hRead,hCore,hSmooth,hMap,hInj⟩ := T.tubularChartRealization U
  refine ⟨fun b hb ↦ hV.inter_closure ⟨hb,T.region_subset_closure_core hU (hSub hb)⟩,
    ⟨value,tube,r,hr,hRead,fun b hb ↦ hCore b hb.2,hSmooth.mono ?_,?_,?_⟩⟩
  · rintro q ⟨⟨b,hb,hbq⟩,hq⟩
    exact ⟨⟨b,hSub hb,hbq⟩,hq⟩
  · intro b hb w
    obtain ⟨hNorm,hTube⟩ := hMap b (hSub hb) w
    exact ⟨hNorm,(T.transportedMap_pullback_eqOn b.1 (hInv b.2 (hSub hb).2) w.property).trans hTube⟩
  · exact fun b hb w hw ↦ hInj b (hSub hb) w hw

omit [IsManifold I ∞ M] [NormedAddCommGroup P] [NormedSpace ℝ P] in
/-- A pure Sobolev map direction leaves the domain parameter fixed and
uses the actual vertical derivative in the transported frame. -/
theorem hasMFDerivAt_transportedMap_direction
    {U : Set P} {b : W × P} (hb : b ∈ T.region U)
    {τ σ : ℂ → ℂ} (hInv : LeftInvOn σ τ d.surface)
    (v : W) (ξ : ℂ → E) (hξ : ContDiffOn ℝ ∞ ξ d.surface)
    (hreal : (v.val : ℂ → E × E × E) =ᵐ[S.measure] weightedJet S d ξ)
    {w : ℂ} (hw : w ∈ d.surface) :
    HasMFDerivAt 𝓘(ℝ) I (fun t : ℝ ↦ (T.map (b.1 + t • v) ∘ σ) (τ w)) 0
      ((1 : ℝ →L[ℝ] ℝ).smulRight ((T.transportedFrame b.1 τ σ w).symm (ξ w))) := by
  have hMap : (fun t : ℝ ↦ (T.map (b.1 + t • v) ∘ σ) (τ w)) =
      fun t : ℝ ↦ T.map (b.1 + t • v) w := by
    funext t
    exact T.transportedMap_pullback_eqOn (b.1 + t • v) hInv hw
  have hFrame : ((T.transportedFrame b.1 τ σ w).symm (ξ w) : E) =
      ((T.frame b.1 w).symm (ξ w) : E) := by
    unfold transportedFrame
    rfl
  have hD := T.hasMFDerivAt_map_direction hb v ξ hξ hreal hw
  rw [hMap]
  exact hFrame.symm ▸ hD

end JainFirst.NativeInterface.PolygonValueTube
