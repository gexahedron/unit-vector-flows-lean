module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Topology.UniformSpace.LocallyUniformConvergence

/-!
# Moving source points in a compactly convergent reading

The source is a closed subset of the complex plane.  Compact uniform
convergence and continuity of the limit imply convergence in the product
of the sequence filter and the relative source neighbourhood filter.
-/

@[expose] public noncomputable section

open Complex Filter Metric Set Topology

namespace JainFirst.Unconditional.NativeLimitUniqueness

set_option autoImplicit false
set_option Elab.async false

/-- Compact convergence on a closed Euclidean source gives local uniform
convergence, including its boundary. -/
theorem locallyUniformOn_of_compact_closed
    {Y : Type*} [UniformSpace Y] {S : Set ℂ} (hS : IsClosed S)
    {f : ℕ → ℂ → Y} {g : ℂ → Y}
    (h : ∀ K : Set ℂ, IsCompact K → K ⊆ S → TendstoUniformlyOn f g atTop K) :
    TendstoLocallyUniformlyOn f g atTop S := by
  intro U hU z _
  let K := S ∩ closedBall z 1
  have hK : IsCompact K := (isCompact_closedBall z 1).inter_left hS
  refine ⟨K, inter_mem self_mem_nhdsWithin
    (mem_nhdsWithin_of_mem_nhds (closedBall_mem_nhds z zero_lt_one)), ?_⟩
  exact h K hK inter_subset_left U hU

/-- Moving points in the same closed source may be substituted into a
sequence that converges uniformly on every compact source set. -/
theorem mixedValues_of_compact_closed
    {Y : Type*} [UniformSpace Y] {S : Set ℂ} (hS : IsClosed S)
    {f : ℕ → ℂ → Y} {g : ℂ → Y}
    (h : ∀ K : Set ℂ, IsCompact K → K ⊆ S → TendstoUniformlyOn f g atTop K)
    (hg : ContinuousOn g S) (z : ℂ) (hz : z ∈ S) :
    Tendsto (fun p : ℕ × ℂ ↦ f p.1 p.2) (atTop ×ˢ 𝓝[S] z) (𝓝 (g z)) := by
  have hloc := locallyUniformOn_of_compact_closed hS h
  have hnear := (tendstoLocallyUniformlyOn_iff_forall_tendsto.1 hloc) z hz
  exact ((hg z hz).tendsto.comp tendsto_snd).congr_uniformity hnear

end JainFirst.Unconditional.NativeLimitUniqueness
