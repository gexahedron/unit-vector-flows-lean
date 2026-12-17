module

public import JainFirst.HigherConvergenceBasic

/-!
# Constant limits on shrinking source windows

Locally uniform convergence on the original closed source controls values at
moving source points, including points approaching its boundary. Consequently
every locally uniform limit of shrinking source rescalings is constant. The
same original sequence and the actual source maps are retained throughout.
No derivative or energy estimate is assumed.
-/

public noncomputable section

open Filter Function Set Topology
open scoped Topology

namespace JainFirst.StripCompactness

set_option autoImplicit false

/-- A source sequence converging within the original closed domain can be
evaluated along any cofinal subsequence of a locally uniformly convergent
map sequence. The limit is the value of the original continuous limit map. -/
theorem nativeC0_tendsto_moving_source
    {X M : Type*} [TopologicalSpace X] [PseudoMetricSpace M]
    {u : ℕ → X → M} {v₀ : X → M} {S : Set X} {z₀ : X}
    (hz₀ : z₀ ∈ S) (hv₀ : ContinuousWithinAt v₀ S z₀)
    (hval : TendstoLocallyUniformlyOn u v₀ atTop S)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {a : ℕ → X} (ha : Tendsto a atTop (𝓝 z₀))
    (hmem : ∀ᶠ n in atTop, a n ∈ S) :
    Tendsto (fun n ↦ u (φ n) (a n)) atTop (𝓝 (v₀ z₀)) := by
  have haS : Tendsto a atTop (𝓝[S] z₀) :=
    tendsto_nhdsWithin_iff.2 ⟨ha, hmem⟩
  exact (HigherConvergence.tendsto_values_of_tendstoLocallyUniformlyOn
    hz₀ hval hv₀).comp (hφ.prodMk haS)

/-- Any embedded limit on shrinking source windows is the constant value
of the original locally uniform limit at the attaching point. Only eventual
source inclusion is required, so the statement includes closed boundary
rescalings and their finite discarded prefixes. -/
theorem nativeC0_rescaled_limit_eq_constant
    {X Z M W : Type*} [TopologicalSpace X] [TopologicalSpace Z]
    [PseudoMetricSpace M] [MetricSpace W]
    {u : ℕ → X → M} {v₀ : X → M} {v : Z → M}
    {S : Set X} {T : Set Z} {z₀ : X}
    (hz₀ : z₀ ∈ S) (hv₀ : ContinuousWithinAt v₀ S z₀)
    (hval : TendstoLocallyUniformlyOn u v₀ atTop S)
    {e : M → W} (he : Continuous e) (hinj : Injective e)
    {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop)
    {g : ℕ → Z → X}
    (hg : ∀ z ∈ T, Tendsto (fun n ↦ g n z) atTop (𝓝 z₀))
    (hmem : ∀ z ∈ T, ∀ᶠ n in atTop, g n z ∈ S)
    (hlim : TendstoLocallyUniformlyOn
      (fun n ↦ e ∘ u (φ n) ∘ g n) (e ∘ v) atTop T) :
    ∀ z ∈ T, v z = v₀ z₀ := by
  intro z hz
  have hsource := nativeC0_tendsto_moving_source hz₀ hv₀ hval hφ
    (hg z hz) (hmem z hz)
  have hknown : Tendsto (fun n ↦ e (u (φ n) (g n z))) atTop
      (𝓝 (e (v₀ z₀))) := (he.tendsto (v₀ z₀)).comp hsource
  exact hinj (tendsto_nhds_unique (hlim.tendsto_at hz) hknown)

end JainFirst.StripCompactness
