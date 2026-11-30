module

public import JainFirst.NativeInterface.PolygonValueTube
public import JainFirst.NativeInterface.V2.HarmonicNormalizedSourceTransport

/-! The weighted target tube on a fixed reference disc gives the actual
off-shell maps and derivatives on varying normalized source domains. -/

@[expose] public noncomputable section

open Function Manifold MeasureTheory Metric Set TauCeti
open scoped ContDiff ENNReal Manifold

namespace JainFirst.NativeInterface.PolygonValueTube

open V2

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [MetricSpace M] [ChartedSpace H M]
  {n : ℕ} {d : Domain n} {S : SobolevData} {F : Fin (n + 1) → ℂ → Submodule ℝ E}
  {p : ℝ≥0∞} [Fact (1 ≤ p)] (T : PolygonValueTube (I := I) (M := M) d S F p)

local notation "W" => PolygonW1p S d F p
local notation "Params" => (Fin (n - 2) → ℝ)
local notation "State" => (W × Params)

/-- The literal off-shell map on the chosen moving physical domain. -/
def movingMap (σ : Params → ℂ → ℂ) (b : State) (z : ℂ) : M :=
  T.map b.1 (σ b.2 z)

/-- Its actual pulled-back tangent frame in reference coordinates. -/
def movingFrame (τ σ : Params → ℂ → ℂ) (b : State) (w : ℂ) :
    TangentSpace I (T.movingMap σ b (τ b.2 w)) ≃L[ℝ] E :=
  T.frame b.1 (σ b.2 (τ b.2 w))

theorem movingMap_pullback {τ σ : Params → ℂ → ℂ} {b : State}
    (hInv : LeftInvOn (σ b.2) (τ b.2) d.surface) {w : ℂ} (hw : w ∈ d.surface) :
    T.movingMap σ b (τ b.2 w) = T.map b.1 w := by
  rw [movingMap, hInv hw]

theorem movingFrame_pullback {τ σ : Params → ℂ → ℂ} {b : State}
    (hInv : LeftInvOn (σ b.2) (τ b.2) d.surface) {w : ℂ} (hw : w ∈ d.surface) :
    (T.movingFrame τ σ b w : E ≃L[ℝ] E) = T.frame b.1 w := by
  rw [movingFrame, hInv hw]

/-- Smooth-core maps are smooth on the genuine moving punctured surface. -/
theorem contMDiffOn_movingMap_core {U : Set Params} {b : State} (hb : b ∈ T.core U)
    (e : Domain n) (σ : Params → ℂ → ℂ)
    (hσ : ContDiffOn ℝ ∞ (σ b.2) e.surface)
    (hMaps : MapsTo (σ b.2) e.surface d.surface) :
    ContMDiffOn 𝓘(ℝ, ℂ) I ∞ (T.movingMap σ b) e.surface := by
  obtain ⟨ξ, hξ, hj⟩ := T.core_has_rawJet hb
  exact (T.contMDiffOn_map_of_smooth_value b.1 ξ hξ hj).comp hσ.contMDiffOn hMaps

/-- The source transport does not alter any of the exact tubular realization. -/
theorem moving_tubularChartRealization (U : Set Params) (τ σ : Params → ℂ → ℂ)
    (hInv : ∀ a ∈ U, LeftInvOn (σ a) (τ a) d.surface) :
    TubularChartRealization (I := I) d.surface S.measure p (weightedJet S d)
      (ContinuousLinearMap.fst ℝ (↥W) Params) (W).subtypeL Prod.snd
      (T.region U) (T.core U) (fun b w ↦ T.movingMap σ b (τ b.2 w)) := by
  obtain ⟨read, tube, r, hr, hRead, hCore, hsmooth, hMap, hInj⟩ := T.tubularChartRealization U
  refine ⟨read, tube, r, hr, hRead, hCore, hsmooth, ?_, hInj⟩
  intro b hb w
  have he := T.movingMap_pullback (hInv b.2 hb.2) w.property
  exact ⟨(hMap b hb w).1, he.trans (hMap b hb w).2⟩

/-- The native moving-domain chart uses the exact same map-direction first
variation, with no auxiliary abstract source action. -/
theorem moving_variationRealization (U : Set Params) (τ σ : Params → ℂ → ℂ)
    (hInv : ∀ a ∈ U, LeftInvOn (σ a) (τ a) d.surface) :
    VariationRealization (I := I) S F p (ContinuousLinearEquiv.refl ℝ (↥W × Params))
      (T.region U) (T.core U) (fun b w ↦ T.movingMap σ b (τ b.2 w)) (T.movingFrame τ σ) := by
  intro b hb ξ v hξ hj w hw
  have h := T.hasMFDerivAt_map_direction hb.2 v ξ hξ hj hw
  have he : (fun t : ℝ ↦ T.movingMap σ (b + t • (v, (0 : Params)))
      (τ (b + t • (v, (0 : Params))).2 w)) =
      (fun t : ℝ ↦ T.map (b.1 + t • v) w) := by
    funext t
    have hs : (b + t • (v, (0 : Params))).2 = b.2 := by simp
    rw [movingMap, hs, hInv b.2 hb.2.2 hw]
    rfl
  change HasMFDerivAt 𝓘(ℝ) I _ 0 _
  simp only [ContinuousLinearEquiv.refl_symm, ContinuousLinearEquiv.refl_apply]
  rw [he]
  have hFrame := T.movingFrame_pullback (hInv b.2 hb.2.2) hw
  change HasMFDerivAt 𝓘(ℝ) I _ 0
    ((1 : ℝ →L[ℝ] ℝ).smulRight ((T.movingFrame τ σ b w : E ≃L[ℝ] E).symm (ξ w)))
  rw [hFrame]
  exact h

end JainFirst.NativeInterface.PolygonValueTube
