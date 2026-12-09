module

public import Mathlib.Topology.Order.Compact
public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.Real.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Uniform compact bounds from exclusion of diverging diagonals

A continuous function has a bound on a compact set for each fixed sequence
index. If there is no common bound, one can therefore select unbounded values
whose sequence indices tend to infinity. Compactness makes their source
points converge after passing to a subsequence. This supplies precisely the
diagonal needed by the native strip rescaling contradiction; finite initial
segments do not require a separate uniform analytic estimate.
-/

public noncomputable section

open Filter Function Set Topology
open scoped Topology

namespace JainFirst.StripCompactness

set_option autoImplicit false

/-- Excluding divergence on every cofinal convergent-source diagonal gives
one bound for the entire original sequence on the same compact source set. -/
theorem nativeC0_compact_uniform_bound_of_no_diverging_diagonal
    {X : Type*} [MetricSpace X]
    (f : ℕ → X → ℝ) (K : Set X) (hK : IsCompact K)
    (hf : ∀ n, ContinuousOn (f n) K)
    (hNo : ∀ (φ : ℕ → ℕ) (z : ℕ → X) (z₀ : X),
      Tendsto φ atTop atTop → (∀ n, z n ∈ K) →
      Tendsto z atTop (𝓝 z₀) →
      ¬ Tendsto (fun n ↦ f (φ n) (z n)) atTop atTop) :
    ∃ C : ℝ, ∀ n z, z ∈ K → f n z ≤ C := by
  classical
  by_contra! hbad
  have hprefix (N : ℕ) : ∃ B : ℝ, ∀ n < N, ∀ z ∈ K, f n z ≤ B := by
    choose b hb using fun n : Fin N ↦ hK.bddAbove_image (hf n)
    obtain ⟨B, hB⟩ := (Set.finite_range b).bddAbove
    refine ⟨B, fun n hn z hz ↦ ?_⟩
    exact (hb ⟨n, hn⟩ ⟨z, hz, rfl⟩).trans
      (hB (mem_range_self (f := b) (⟨n, hn⟩ : Fin N)))
  have hex (N : ℕ) :
      ∃ (n : ℕ) (z : X), N ≤ n ∧ z ∈ K ∧ (N : ℝ) < f n z := by
    obtain ⟨B, hB⟩ := hprefix N
    obtain ⟨n, z, hz, hlarge⟩ := hbad (max (N : ℝ) B)
    have hn : N ≤ n := by
      by_contra h
      exact (not_lt_of_ge (hB n (Nat.lt_of_not_ge h) z hz))
        (lt_of_le_of_lt (le_max_right _ _) hlarge)
    exact ⟨n, z, hn, hz, lt_of_le_of_lt (le_max_left _ _) hlarge⟩
  choose φ z hφ hz hlarge using hex
  have hφlim : Tendsto φ atTop atTop := tendsto_atTop_mono hφ tendsto_id
  have hdiv : Tendsto (fun n ↦ f (φ n) (z n)) atTop atTop :=
    tendsto_atTop_mono (fun n ↦ (hlarge n).le) tendsto_natCast_atTop_atTop
  obtain ⟨z₀, _, σ, hσ, hzlim⟩ := hK.tendsto_subseq hz
  exact hNo (φ ∘ σ) (z ∘ σ) z₀ (hφlim.comp hσ.tendsto_atTop)
    (fun n ↦ hz (σ n)) hzlim (hdiv.comp hσ.tendsto_atTop)

end JainFirst.StripCompactness
