module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Topology.Sequences

/-!
# Escape from compact sets from excluded subsequential limits

This is the complete generic action
`generic-topology--escape-from-unique-limits`.

The map is arbitrary: neither continuity nor Hausdorffness is assumed.
The exclusion hypothesis and compactness both use the same given topology
on the first-countable target. In a native application, exclusion of the
interior limits remains a separate geometric premise.

Nonnegative real numbers realize the original domain `[0, infinity)`.
-/

public section

open Filter Set
open scoped Topology NNReal

namespace JainFirst.Unconditional.CompactEscape

/-- If every sequence of old times tending to infinity has no strictly
increasing subsequence whose images converge in the given first-countable
target, then the same map eventually leaves every compact subset.

Failure of escape supplies times `t n >= n` in one fixed compact set.
Compact subsequence extraction contradicts the original exclusion
hypothesis without changing the map, the topology, or the chosen times. -/
theorem eventually_not_mem_of_no_convergent_subsequence
    {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]
    (c : ℝ≥0 → X)
    (hexclude : ∀ t : ℕ → ℝ≥0, Tendsto t atTop atTop →
      ∀ φ : ℕ → ℕ, StrictMono φ →
        ∀ x : X, ¬ Tendsto (fun n => c (t (φ n))) atTop (𝓝 x)) :
    ∀ K : Set X, IsCompact K → ∀ᶠ t in atTop, c t ∉ K := by
  classical
  intro K hK
  by_contra hescape
  have htimes : ∀ n : ℕ, ∃ t : ℝ≥0, (n : ℝ≥0) ≤ t ∧ c t ∈ K := by
    intro n
    by_contra h
    apply hescape
    exact Filter.eventually_atTop.2
      ⟨(n : ℝ≥0), fun t ht hmem => h ⟨t, ht, hmem⟩⟩
  choose t ht hmem using htimes
  have htend : Tendsto t atTop atTop := by
    refine Filter.tendsto_atTop_atTop.2 ?_
    intro b
    obtain ⟨N, hN⟩ := exists_nat_ge b
    refine ⟨N, fun n hn => ?_⟩
    exact hN.trans ((Nat.cast_le.mpr hn).trans (ht n))
  obtain ⟨x, _, φ, hφ, hlim⟩ := hK.tendsto_subseq hmem
  exact hexclude t htend φ hφ x hlim

end JainFirst.Unconditional.CompactEscape
