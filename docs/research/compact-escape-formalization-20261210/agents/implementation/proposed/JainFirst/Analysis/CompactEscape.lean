module

public import Mathlib.Topology.Sequences
public import Mathlib.Algebra.Order.Archimedean.Real.Basic

/-!
# Escape compact sets from divergent-time subsequence exclusion

This generic implication retains the original closed half-ray and topology.
It constructs neither the map nor its geometric exclusion premise.
-/

@[expose] public noncomputable section

open Filter Function Set TopologicalSpace Topology

namespace JainFirst.Analysis.CompactEscape

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]

/-- If every strictly monotone subsequence at divergent real times has no
limit in `X`, the same half-ray map eventually avoids each compact set.
Continuity and Hausdorffness are unnecessary for this implication. -/
theorem eventually_not_mem_compact_of_no_divergent_subsequence
    (c : Ici (0 : ℝ) → X)
    (hNo : ∀ s : ℕ → Ici (0 : ℝ),
      Tendsto (fun n => (s n : ℝ)) atTop atTop →
        ∀ φ : ℕ → ℕ, StrictMono φ →
          ∀ x : X, ¬ Tendsto (c ∘ s ∘ φ) atTop (𝓝 x))
    (K : Set X) (hK : IsCompact K) :
    ∀ᶠ t : Ici (0 : ℝ) in atTop, c t ∉ K := by
  classical
  by_contra hEscape
  have hFrequent : ∃ᶠ t : Ici (0 : ℝ) in atTop, c t ∈ K := by
    simpa only [Filter.Frequently, not_not] using hEscape
  have hChoose : ∀ n : ℕ, ∃ t : Ici (0 : ℝ), (n : ℝ) ≤ (t : ℝ) ∧ c t ∈ K := by
    intro n
    obtain ⟨t, hnt, htK⟩ :=
      Filter.frequently_atTop.1 hFrequent ⟨(n : ℝ), Nat.cast_nonneg n⟩
    exact ⟨t, hnt, htK⟩
  choose s hs hsK using hChoose
  have hsTop : Tendsto (fun n => (s n : ℝ)) atTop atTop := by
    refine Filter.tendsto_atTop.2 fun T => ?_
    obtain ⟨N, hNT⟩ := exists_nat_ge T
    exact (Filter.eventually_ge_atTop N).mono fun n hn =>
      hNT.trans ((Nat.cast_le.mpr hn).trans (hs n))
  obtain ⟨x, _hxK, φ, hφ, hConverges⟩ := hK.tendsto_subseq hsK
  exact hNo s hsTop φ hφ x (by
    simpa only [Function.comp_assoc] using hConverges)

/-- Escape from the same compact set as an actual nonnegative time bound.
The bound is a conclusion, not an additional uniform exclusion premise. -/
theorem exists_ray_bound_of_no_divergent_subsequence
    (c : Ici (0 : ℝ) → X)
    (hNo : ∀ s : ℕ → Ici (0 : ℝ),
      Tendsto (fun n => (s n : ℝ)) atTop atTop →
        ∀ φ : ℕ → ℕ, StrictMono φ →
          ∀ x : X, ¬ Tendsto (c ∘ s ∘ φ) atTop (𝓝 x))
    (K : Set X) (hK : IsCompact K) :
    ∃ T : Ici (0 : ℝ), ∀ t : Ici (0 : ℝ), T ≤ t → c t ∉ K := by
  exact Filter.eventually_atTop.1
    (eventually_not_mem_compact_of_no_divergent_subsequence c hNo K hK)

end JainFirst.Analysis.CompactEscape
