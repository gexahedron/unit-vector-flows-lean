module

public import JainFirst.Analysis.FiniteCompactPartition

/-! Larger partition guards also preserve the derivatives of supported reads. -/

public noncomputable section

open Filter Function Set
open scoped BigOperators ContDiff Topology

namespace JainFirst.Analysis

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- The insertion guard is identically one on a neighborhood of every
point in the supported part of the actual compact body. -/
theorem exists_finite_compact_partition_with_guard_neighborhood
    {K : Set E} (hK : IsCompact K)
    (U : ι → Set E) (hU : ∀ i, IsOpen (U i)) (hCover : K ⊆ ⋃ i, U i) :
    ∃ (F : Finset ι) (ρ η : F → E → ℝ),
      (∀ i, ContDiff ℝ ∞ (ρ i) ∧ range (ρ i) ⊆ Icc 0 1 ∧ tsupport (ρ i) ⊆ U i) ∧
      (∀ i, ContDiff ℝ ∞ (η i) ∧ range (η i) ⊆ Icc 0 1 ∧
        HasCompactSupport (η i) ∧ tsupport (η i) ⊆ U i) ∧
      (∀ z ∈ K, ∑ i, ρ i z = 1) ∧
      ∀ i z, z ∈ K ∩ tsupport (ρ i) → η i =ᶠ[𝓝 z] fun _ ↦ 1 := by
  classical
  obtain ⟨F, ρ, _, hρ, _, hSum, _⟩ :=
    exists_finite_guarded_compact_partition hK U hU hCover
  have hGuard (i : F) :=
    (hK.inter_right (isClosed_tsupport (ρ i))).exists_contDiff_cutoff_eventuallyEq_one
      (hU i) (fun _ hz ↦ (hρ i).2.2 hz.2)
  choose η hη hRange hOne hCompact hSupport using hGuard
  exact ⟨F, ρ, η, hρ, fun i ↦ ⟨hη i, hRange i, hCompact i, hSupport i⟩,
    hSum, hOne⟩

omit [FiniteDimensional ℝ E] in
/-- A guard equal to one on a closed relative support preserves the full
within derivative, including at regular boundary points of the source. -/
theorem scalar_guard_fderivWithin_of_closed_support {s K : Set E} (hK : IsClosed K)
    (f η : E → ℝ) (hSupport : ∀ z ∈ s, f z ≠ 0 → z ∈ K)
    (hGuard : ∀ z ∈ K, η z = 1) {z : E} (hz : z ∈ s) :
    η z • fderivWithin ℝ f s z = fderivWithin ℝ f s z := by
  by_cases hzK : z ∈ K
  · rw [hGuard z hzK, one_smul]
  · have he : f =ᶠ[𝓝[s] z] fun _ ↦ (0 : ℝ) := by
      filter_upwards [mem_nhdsWithin_of_mem_nhds (hK.isOpen_compl.mem_nhds hzK),
        self_mem_nhdsWithin] with w hwK hws
      by_contra hw
      exact hwK (hSupport w hws hw)
    rw [he.fderivWithin_eq_of_mem hz]
    simp only [fderivWithin_const_apply, smul_zero]

end JainFirst.Analysis
