module

public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Splice

/-!
# One inverse bound for a finite collection of continuation breakings

The original completed source and target of every breaking are retained.
They may be heterogeneous and depend on the neck.  Taking finite maxima
only enlarges the inverse bound and neck threshold; it selects no new
datum, weight, frame, physical phase, or correction.

Finiteness of the actual geometric carrier is a separate input.  This
file does not replace that carrier by a finite sample.
-/

@[expose] public noncomputable section

open Function Set

namespace JainFirst.Unconditional.ContinuationBreakingSlicedInverse

set_option autoImplicit false

variable {ι : Type} [Finite ι] {X Y : ι → ℝ → Type}
  [∀ i R, NormedAddCommGroup (X i R)] [∀ i R, NormedSpace ℝ (X i R)]
  [∀ i R, NormedAddCommGroup (Y i R)] [∀ i R, NormedSpace ℝ (Y i R)]

/-- Choose one bound and one later neck over a finite original carrier.
The pointwise inverse, its exact range, the original phase, and the
original operator are preserved.  The statement permits heterogeneous
targets, as required by the compact and moving continuation problems. -/
theorem exists_common_onePhaseInverse_of_finite
    (D : ∀ i R, X i R →L[ℝ] Y i R) (phase : ∀ i R, X i R →L[ℝ] ℝ)
    (start : ℝ)
    (hMember : ∀ i, ∃ M : ℝ, 0 < M ∧ ∃ N : ℝ, ∀ R, N ≤ R →
      ∃ Q : Y i R →L[ℝ] X i R,
        (D i R).comp Q = ContinuousLinearMap.id ℝ (Y i R) ∧
        Q.range = (phase i R).ker ∧
        InjOn (D i R) ((phase i R).ker : Set (X i R)) ∧
        ((D i R).prod (phase i R)).IsInvertible ∧
        Module.finrank ℝ (D i R).ker = 1 ∧ ‖Q‖ ≤ M) :
    ∃ M : ℝ, 0 < M ∧ ∃ N : ℝ, start ≤ N ∧ ∀ i R, N ≤ R →
      ∃ Q : Y i R →L[ℝ] X i R,
        (D i R).comp Q = ContinuousLinearMap.id ℝ (Y i R) ∧
        Q.range = (phase i R).ker ∧
        InjOn (D i R) ((phase i R).ker : Set (X i R)) ∧
        ((D i R).prod (phase i R)).IsInvertible ∧
        Module.finrank ℝ (D i R).ker = 1 ∧ ‖Q‖ ≤ M := by
  classical
  choose bound _ neck inverse using hMember
  obtain ⟨B, hB⟩ := (Set.finite_range bound).bddAbove
  obtain ⟨N, hN⟩ := (Set.finite_range neck).bddAbove
  refine ⟨max 1 B, lt_of_lt_of_le zero_lt_one (le_max_left _ _),
    max start N, le_max_left _ _, ?_⟩
  intro i R hR
  have hiR : neck i ≤ R := (hN (mem_range_self i)).trans ((le_max_right _ _).trans hR)
  obtain ⟨Q, hQ, hRange, hInj, hAug, hRank, hNorm⟩ := inverse i R hiR
  exact ⟨Q, hQ, hRange, hInj, hAug, hRank,
    hNorm.trans ((hB (mem_range_self i)).trans (le_max_right _ _))⟩

end JainFirst.Unconditional.ContinuationBreakingSlicedInverse
