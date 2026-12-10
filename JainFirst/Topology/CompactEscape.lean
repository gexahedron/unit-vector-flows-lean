module

public import Mathlib.Topology.Sequences
public import Mathlib.Topology.Instances.NNReal.Lemmas
public import Mathlib.Order.Filter.AtTopBot.Archimedean

/-!
# Escape from compact sets from excluded subsequential limits

This proves `generic-topology--escape-from-unique-limits` for the
original nonnegative real parameter. No continuity of the curve and no
Hausdorff assumption on its target are used. First countability is used
only in the compact-subsequence theorem.

The more general first theorem records the cofinal sequence used in the
contrapositive argument. The nonnegative-real specialization supplies the
natural numbers, so its hypothesis is exactly the original action.
-/

public section

open Filter Set Topology
open scoped NNReal

namespace JainFirst.Topology.CompactEscape

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X]

/-- If every sequence of parameters tending to infinity has no convergent
image subsequence, the image eventually avoids each compact set.
The parameter order is supplied with an explicit cofinal sequence. -/
theorem eventually_not_mem_of_no_subseq_limits
    {ι : Type*} [Preorder ι] [IsDirectedOrder ι] [Nonempty ι]
    (c : ι → X) (a : ℕ → ι) (ha : Tendsto a atTop atTop)
    (hlim : ∀ t : ℕ → ι, Tendsto t atTop atTop →
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x : X,
        ¬ Tendsto (fun n => c (t (φ n))) atTop (𝓝 x))
    (K : Set X) (hK : IsCompact K) :
    ∀ᶠ t in atTop, c t ∉ K := by
  classical
  by_contra hesc
  have hfreq : ∃ᶠ t in atTop, c t ∈ K := hesc
  have hw : ∀ n : ℕ, ∃ t : ι, a n ≤ t ∧ c t ∈ K :=
    fun n => (frequently_atTop.1 hfreq) (a n)
  choose t hta htc using hw
  have ht : Tendsto t atTop atTop := by
    refine tendsto_atTop.2 ?_
    intro b
    exact (ha.eventually (eventually_ge_atTop b)).mono
      (fun n hn => hn.trans (hta n))
  obtain ⟨x, _, φ, hφ, hconv⟩ := hK.tendsto_subseq htc
  exact hlim t ht φ hφ x (by simpa only [Function.comp_def] using hconv)

/-- The original compact-escape action for a curve on `[0, ∞)`.
The subsequence is strictly increasing, and convergence is in the given
topology of `X`. The curve need not be continuous. -/
theorem eventually_not_mem_of_no_subseq_limits_nnreal
    (c : ℝ≥0 → X)
    (hlim : ∀ t : ℕ → ℝ≥0, Tendsto t atTop atTop →
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x : X,
        ¬ Tendsto (fun n => c (t (φ n))) atTop (𝓝 x))
    (K : Set X) (hK : IsCompact K) :
    ∀ᶠ t in atTop, c t ∉ K :=
  eventually_not_mem_of_no_subseq_limits c (fun n : ℕ => (n : ℝ≥0))
    tendsto_natCast_atTop_atTop hlim K hK

/-- Explicit threshold form of the same original action, simultaneously
quantified over every compact subset of the original target space. -/
theorem eventually_outside_compacts_of_no_subseq_limits
    (c : ℝ≥0 → X)
    (hlim : ∀ t : ℕ → ℝ≥0, Tendsto t atTop atTop →
      ∀ φ : ℕ → ℕ, StrictMono φ → ∀ x : X,
        ¬ Tendsto (fun n => c (t (φ n))) atTop (𝓝 x)) :
    ∀ K : Set X, IsCompact K →
      ∃ T : ℝ≥0, ∀ t : ℝ≥0, T ≤ t → c t ∉ K := by
  intro K hK
  exact eventually_atTop.1
    (eventually_not_mem_of_no_subseq_limits_nnreal c hlim K hK)

end JainFirst.Topology.CompactEscape

