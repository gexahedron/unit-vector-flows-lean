module

public import Mathlib.Geometry.Manifold.PartitionOfUnity
public import TauCeti.Analysis.Calculus.BumpFunction.Cutoff

/-! Finite smooth partitions on compact bodies with larger insertion cutoffs. -/

public noncomputable section

open Filter Function Set
open scoped BigOperators ContDiff Manifold Topology

namespace JainFirst.Analysis

variable {E ι : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

/-- A finite subordinate body partition has compactly supported insertion
guards equal to one wherever its body weights can contribute. -/
theorem exists_finite_guarded_compact_partition {K : Set E} (hK : IsCompact K)
    (U : ι → Set E) (hU : ∀ i, IsOpen (U i)) (hCover : K ⊆ ⋃ i, U i) :
    ∃ (F : Finset ι) (ρ η : F → E → ℝ),
      (∀ i, ContDiff ℝ ∞ (ρ i) ∧ range (ρ i) ⊆ Icc 0 1 ∧ tsupport (ρ i) ⊆ U i) ∧
      (∀ i, ContDiff ℝ ∞ (η i) ∧ range (η i) ⊆ Icc 0 1 ∧
        HasCompactSupport (η i) ∧ tsupport (η i) ⊆ U i) ∧
      (∀ z ∈ K, ∑ i, ρ i z = 1) ∧
      ∀ i z, z ∈ K → η i z * ρ i z = ρ i z := by
  classical
  obtain ⟨F, hF⟩ := hK.elim_finite_subcover U hU hCover
  have hFiniteCover : K ⊆ ⋃ i : F, U i := by
    intro z hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hF hz)
    obtain ⟨hiF, hzi⟩ := mem_iUnion.1 hi
    exact mem_iUnion.2 ⟨⟨i, hiF⟩, hzi⟩
  obtain ⟨ρ, hρU⟩ := SmoothPartitionOfUnity.exists_isSubordinate
    𝓘(ℝ, E) hK.isClosed (fun i : F ↦ U i) (fun i ↦ hU i) hFiniteCover
  have hGuard (i : F) :=
    (hK.inter_right (isClosed_tsupport (ρ i))).exists_contDiff_cutoff_eventuallyEq_one
      (hU i) (fun _ hz ↦ hρU i hz.2)
  choose η hη hrη hηone hηc hηU using hGuard
  refine ⟨F, (fun i ↦ ρ i), η, fun i ↦ ?_,
    fun i ↦ ⟨hη i, hrη i, hηc i, hηU i⟩, ?_, ?_⟩
  · exact ⟨(ρ i).contMDiff.contDiff, fun _ hz ↦ by
      obtain ⟨z, rfl⟩ := hz
      exact ⟨ρ.nonneg i z, ρ.le_one i z⟩, hρU i⟩
  · intro z hz
    simpa only [finsum_eq_sum_of_fintype] using ρ.sum_eq_one hz
  · intro i z hz
    by_cases hzero : ρ i z = 0
    · simp only [hzero, mul_zero]
    · rw [(hηone i z ⟨hz, subset_tsupport (ρ i) hzero⟩).self_of_nhds, one_mul]

end JainFirst.Analysis
