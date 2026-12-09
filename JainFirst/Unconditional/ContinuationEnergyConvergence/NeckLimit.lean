module

public import JainFirst.Unconditional.ContinuationEnergyConvergence.WeightedL2
public import Mathlib.Order.Filter.AtTopBot.CountablyGenerated

/-!
# The limit on the complete original neck tail

The original family is defined for every real neck length above its retained
threshold. A proof along every cofinal sequence establishes the limit on that
whole tail. The subtype and its filter retain the threshold and do not replace
the family by a subsequence or by a newly selected correction.
-/

@[expose] public noncomputable section

open Filter Set Topology

namespace JainFirst.Unconditional.ContinuationEnergyConvergence

set_option autoImplicit false

/-- Sequence arguments on the unchanged real neck tail prove its actual
filter limit. The universal sequence hypothesis includes every original neck
length above `N`, with no continuity assumption on the correction family. -/
theorem tendsto_on_neck_tail_of_forall_sequences
    {Y : Type*} [TopologicalSpace Y] (N : ℝ) (f : Ici N → Y) (limit : Y)
    (h : ∀ (length : ℕ → ℝ), Tendsto length atTop atTop →
      ∀ (hNeck : ∀ n, N ≤ length n),
        Tendsto (fun n ↦ f ⟨length n, hNeck n⟩) atTop (𝓝 limit)) :
    Tendsto f (comap (fun R : Ici N ↦ (R : ℝ)) atTop) (𝓝 limit) := by
  apply tendsto_of_seq_tendsto
  intro sequence hSequence
  exact h (fun n ↦ (sequence n : ℝ)) (tendsto_comap_iff.mp hSequence)
    (fun n ↦ (sequence n).property)

/-- The actual neck-tail limit restricts to every cofinal sequence while
retaining the supplied original threshold proofs. -/
theorem tendsto_on_neck_tail_comp_sequence
    {Y : Type*} [TopologicalSpace Y] {N : ℝ} {f : Ici N → Y} {limit : Y}
    (h : Tendsto f (comap (fun R : Ici N ↦ (R : ℝ)) atTop) (𝓝 limit))
    (length : ℕ → ℝ) (hLength : Tendsto length atTop atTop)
    (hNeck : ∀ n, N ≤ length n) :
    Tendsto (fun n ↦ f ⟨length n, hNeck n⟩) atTop (𝓝 limit) := by
  exact h.comp (tendsto_comap_iff.mpr hLength)

end JainFirst.Unconditional.ContinuationEnergyConvergence
