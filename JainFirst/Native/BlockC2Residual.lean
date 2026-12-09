module

public import JainFirst.Native.SliceCornerChords
public import JainFirst.NativeInterface.Data
public import JainFirst.StripBubble3Footprints
import all JainFirst.StripBubble2Footprints

/-!
# Native residual masses under further subsequences

A residual liminf need not be preserved by a further subsequence. First realize
it as a limit; every further strictly increasing subsequence then preserves it.
Removing a contained footprint with a full mass limit gives an exact residual
limit and pays the component area from that same budget.

These statements use actual native densities across arbitrary classes. They do
not construct compatible rescalings, a stable tree, or an integral class prism.
The mass-limit hypothesis on a removed footprint is explicit.
-/

public noncomputable section

open Filter Function MeasureTheory Set TauCeti
open JainFirst.Floer JainFirst.Floer.V4 JainFirst.StripCompactness
open scoped ContDiff Manifold Topology

namespace JainFirst.Native.Slice.Block

set_option backward.isDefEq.respectTransparency false

variable {t : ℝ} {input output : Chord t}

/-- A bounded native sequence has a residual-mass subsequence whose budget is preserved
by every further strictly increasing subsequence. No class has been fixed. -/
theorem exists_block_residual_subseq (u : ℕ → NativeInterface.Strip input output)
    {A : ℝ} (hA : ∀ n, (u n).energy ≤ A) (S : ℕ → Set ℂ) :
    ∃ σ : ℕ → ℕ, StrictMono σ ∧
      Tendsto (fun n ↦ ∫ z in S (σ n), (u (σ n)).complexDensity z)
        atTop (𝓝 (residualEnergy u S)) ∧
      ∀ τ : ℕ → ℕ, StrictMono τ →
        residualEnergy (fun n ↦ u (σ (τ n))) (fun n ↦ S (σ (τ n))) =
          residualEnergy u S := by
  obtain ⟨σ, hσ, hmass⟩ := exists_subseq_tendsto_residualEnergy u hA S
  refine ⟨σ, hσ, hmass, fun τ hτ ↦ ?_⟩
  exact (hmass.comp hτ.tendsto_atTop).liminf_eq

/-- Full footprint mass convergence gives exact native residual accounting after an
arbitrary further subsequence. The residual convergence is obtained, not assumed. -/
theorem block_residual_mass_removal (u : ℕ → NativeInterface.Strip input output)
    (S P : ℕ → Set ℂ) (hP : ∀ n, MeasurableSet (P n))
    {r a : ℝ}
    (hS : Tendsto (fun n ↦ ∫ z in S n, (u n).complexDensity z) atTop (𝓝 r))
    {τ : ℕ → ℕ} (hτ : StrictMono τ)
    (hPS : ∀ᶠ n in atTop, P n ⊆ S (τ n))
    (hmass : Tendsto (fun n ↦ ∫ z in P n, (u (τ n)).complexDensity z) atTop (𝓝 a)) :
    Tendsto (fun n ↦ ∫ z in S (τ n) \ P n, (u (τ n)).complexDensity z)
      atTop (𝓝 (r - a)) ∧
      residualEnergy (fun n ↦ u (τ n)) (fun n ↦ S (τ n) \ P n) = r - a ∧ a ≤ r := by
  have heq : ∀ᶠ n in atTop,
      (∫ z in S (τ n) \ P n, (u (τ n)).complexDensity z) =
        (∫ z in S (τ n), (u (τ n)).complexDensity z) -
          ∫ z in P n, (u (τ n)).complexDensity z := by
    filter_upwards [hPS] with n hn
    exact setIntegral_sdiff (hP n) (u (τ n)).integrable_complexDensity.integrableOn hn
  have hlim := ((hS.comp hτ.tendsto_atTop).sub hmass).congr'
    (heq.mono fun _ hn ↦ hn.symm)
  have hnonneg : 0 ≤ r - a := ge_of_tendsto' hlim fun n ↦
    setIntegral_nonneg_of_ae (Eventually.of_forall (u (τ n)).complexDensity_nonneg)
  exact ⟨hlim, hlim.liminf_eq, by linarith⟩

end JainFirst.Native.Slice.Block
