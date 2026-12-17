module

public import JainFirst.StripNativeConcentration
import all JainFirst.StripCompactnessConcentration

/-!
# A single labelled native limit off finite concentration

The complete closed strip and the true native density are used for the selection.
The subsequence and exceptional set are shared by the target-valued limit, both
boundary traces, and compact-set derivative bounds.
-/

public noncomputable section

open Complex Filter Function Manifold MeasureTheory Metric Set TauCeti Topology
open scoped ContDiff Manifold Topology

namespace JainFirst.StripCompactness

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000

variable {E H M W : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  [MetricSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [CompactSpace M]
  [NormedAddCommGroup W] [NormedSpace ℝ W] [FiniteDimensional ℝ W]
  {form : SmoothTwoForm I M} {D : Floer.StripData form} {L₀ L₁ : Set M}
  {F₀ H₀ N₀ F₁ H₁ N₁ : Type}
  [NormedAddCommGroup F₀] [NormedSpace ℝ F₀] [FiniteDimensional ℝ F₀]
  [TopologicalSpace H₀] {I₀ : ModelWithCorners ℝ F₀ H₀} [I₀.Boundaryless]
  [TopologicalSpace N₀] [ChartedSpace H₀ N₀] [IsManifold I₀ ∞ N₀] [CompactSpace N₀]
  [NormedAddCommGroup F₁] [NormedSpace ℝ F₁] [FiniteDimensional ℝ F₁]
  [TopologicalSpace H₁] {I₁ : ModelWithCorners ℝ F₁ H₁} [I₁.Boundaryless]
  [TopologicalSpace N₁] [ChartedSpace H₁ N₁] [IsManifold I₁ ∞ N₁] [CompactSpace N₁]

/-- Bounded-energy native strips with zero Hamiltonian and a fixed smooth
strip-time-dependent structure have a labelled limit off a single finite set.
Every point of this set consumes a common positive amount of the original
native density. The bound permits sequences of different integral classes. -/
theorem exists_homogeneousStrip_concentration_subseq
    (hω : form.IsSymplectic) {e : M → W}
    (he : Isometry e) (he' : IsImmersion I 𝓘(ℝ, W) ∞ e)
    {j₀ : N₀ → M} {j₁ : N₁ → M}
    (hj₀ : hω.isNondegenerate.IsLagrangianEmbedding I₀ j₀)
    (hj₁ : hω.isNondegenerate.IsLagrangianEmbedding I₁ j₁)
    (hL₀ : L₀ = range j₀) (hL₁ : L₁ = range j₁)
    (hH : ∀ t x, D.hamiltonian (t, x) = 0) :
    ∃ δ > 0, ∀ {input output : Floer.HamiltonianChord D L₀ L₁}
      (u : ℕ → Floer.Strip D input output) {A : ℝ}, (∀ n, (u n).energy ≤ A) →
      ∃ (σ : ℕ → ℕ) (Z : Finset ℂ) (v : ℂ → M),
        StrictMono σ ∧ ↑Z ⊆ complexStrip ∧ (Z.card : ℝ) * δ ≤ A ∧
        (∀ z ∈ Z, ∀ r > 0, ∀ᶠ n in atTop,
          δ ≤ ∫ w in ball z r ∩ complexStrip, (u (σ n)).complexDensity w) ∧
        ContinuousOn v (complexStrip \ ↑Z) ∧
        TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap) v atTop
          (complexStrip \ ↑Z) ∧
        (∀ z ∈ complexStrip \ ↑Z, z.im = 0 → v z ∈ L₀) ∧
        (∀ z ∈ complexStrip \ ↑Z, z.im = 1 → v z ∈ L₁) ∧
        ∀ K, IsCompact K → K ⊆ complexStrip \ ↑Z →
          ∃ C, ∀ n, ∀ z ∈ K,
            ‖fderivWithin ℝ (e ∘ (u (σ n)).complexMap) complexStrip z‖ ≤ C := by
  classical
  obtain ⟨δ, hδ, hcost⟩ := exists_native_concentration_cost hω he.isEmbedding he' hj₀ hj₁
    hL₀ hL₁ hH
  refine ⟨δ, hδ, ?_⟩
  intro input output u A hA
  have hf (n : ℕ) : ContDiffOn ℝ 1 (e ∘ (u n).complexMap) complexStrip :=
    contMDiffOn_iff_contDiffOn.1
      ((he'.contMDiff.comp_contMDiffOn (u n).complexMap_smooth).of_le (by simp))
  have hA' (n : ℕ) : (∫ z in complexStrip, (u n).complexDensity z) ≤ A :=
    (setIntegral_le_integral (u n).integrable_complexDensity
      (Eventually.of_forall (u n).complexDensity_nonneg)).trans
        ((u n).integral_complexDensity.trans_le (hA n))
  obtain ⟨σ, Z, w, hσ, hZS, hcard, hmass, hw, himage, hlim, hgrad⟩ :=
    exists_locallyUniformlyOn_subseq_off_finset_of_concentration
      isClosed_complexStrip convex_complexStrip uniqueDiffOn_complexStrip
      (isCompact_range he.continuous) hf (fun n z _ ↦ mem_range_self ((u n).complexMap z)) hδ
      (fun n z _ ↦ (u n).complexDensity_nonneg z)
      (fun n ↦ (u n).integrable_complexDensity.integrableOn) hA'
      (fun φ _ z x hz hx hlim hblow r hr ↦ hcost (fun n ↦ u (φ n)) (fun n ↦ hA (φ n))
        hz hx hlim hblow r hr)
  let S := complexStrip \ (Z : Set ℂ)
  let v (z : ℂ) : M := if hz : z ∈ S then (himage hz).choose else (u 0).complexMap z
  have heq (z : ℂ) (hz : z ∈ S) : e (v z) = w z := by
    dsimp only [v]
    rw [dite_eq_left hz]
    exact (himage hz).choose_spec
  have hv : ContinuousOn v S := he.isEmbedding.isInducing.continuousOn_iff.2
    (hw.congr fun z hz ↦ heq z hz)
  have hvlim : TendstoLocallyUniformlyOn (fun n ↦ (u (σ n)).complexMap) v atTop S := by
    apply Metric.tendstoLocallyUniformlyOn_iff.2
    intro ε hε z hz
    obtain ⟨T, hT, hn⟩ := Metric.tendstoLocallyUniformlyOn_iff.1 hlim ε hε z hz
    refine ⟨T ∩ S, inter_mem hT self_mem_nhdsWithin, hn.mono fun n hn y hy ↦ ?_⟩
    rw [← he.dist_eq, heq y hy.2]
    exact hn y hy.1
  refine ⟨σ, Z, v, hσ, hZS, hcard, hmass, hv, hvlim, ?_, ?_, hgrad⟩
  · intro z hz hz₀
    have hclosed : IsClosed L₀ := hL₀ ▸ (isCompact_range hj₀.isEmbedding.continuous).isClosed
    apply hclosed.mem_of_tendsto (hvlim.tendsto_at hz)
    apply Eventually.of_forall
    intro n
    have h : z = (z.re : ℂ) := by apply Complex.ext <;> simp [hz₀]
    rw [h]
    exact (u (σ n)).complexMap_lower z.re
  · intro z hz hz₁
    have hclosed : IsClosed L₁ := hL₁ ▸ (isCompact_range hj₁.isEmbedding.continuous).isClosed
    apply hclosed.mem_of_tendsto (hvlim.tendsto_at hz)
    apply Eventually.of_forall
    intro n
    have h : z = (z.re : ℂ) + Complex.I := by apply Complex.ext <;> simp [hz₁]
    rw [h]
    exact (u (σ n)).complexMap_upper z.re

end JainFirst.StripCompactness
