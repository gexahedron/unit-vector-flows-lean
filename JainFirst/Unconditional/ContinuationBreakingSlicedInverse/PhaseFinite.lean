module

public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.PhaseBound

/-!
# Common phase estimates on a finite original breaking carrier

The original compact tests and original weight are supplied once. A single
constant bounds every retained phase before the breaking, alignment, shift,
and trace-plane quantifiers. Fibres may differ between breaking problems.
Finiteness is required of the supplied carrier itself; no finite sample or
replacement phase is chosen. The assertion includes the empty carrier.
-/

@[expose] public noncomputable section

open Function Set
open scoped ENNReal

namespace JainFirst.Unconditional.ContinuationBreakingSlicedInverse

open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices
open JainFirst.Native.StripAnalysis
open JainFirst.NativeInterface.V2

set_option autoImplicit false

local instance : Fact ((1 : ℝ≥0∞) ≤ 4) := ⟨by norm_num⟩

variable {ι : Type} [Finite ι] {E : ι → Type}
  [∀ i, NormedAddCommGroup (E i)] [∀ i, NormedSpace ℝ (E i)]

/-- One positive constant supplies both the scaled and unscaled estimates
on the entire supplied finite carrier, with heterogeneous original fibres.
The same test, source norm, and weight occur in both inequalities. -/
theorem exists_common_physicalPhase_bounds
    (K : ∀ i, InteriorPhaseTest (E i)) (δ : ℝ) (hδ : 0 ≤ δ) :
    ∃ B > (0 : ℝ), ∀ (i : ι) (e : E i ≃ₗᵢ[ℝ] E i) (a : ℝ)
      (planes : Bool → ℝ → Submodule ℝ (E i)),
      ‖Real.exp (δ * |a|) •
        ((K i).sourceFunctional hδ a e.toContinuousLinearEquiv :
          StripW1p δ planes 4 →L[ℝ] ℝ)‖ ≤ B ∧
      ‖((K i).sourceFunctional hδ a e.toContinuousLinearEquiv :
          StripW1p δ planes 4 →L[ℝ] ℝ)‖ ≤ B * Real.exp (-δ * |a|) := by
  classical
  have hMember := fun i ↦ (K i).exists_uniform_neckScaled_source_bound_isometries δ hδ
  choose bound _ hbound using hMember
  obtain ⟨M, hM⟩ := (Set.finite_range bound).bddAbove
  let B := max 1 M
  have hB : 0 < B := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  refine ⟨B, hB, ?_⟩
  intro i e a planes
  let f : StripW1p δ planes 4 →L[ℝ] ℝ :=
    (K i).sourceFunctional hδ a e.toContinuousLinearEquiv
  have hs : ‖Real.exp (δ * |a|) • f‖ ≤ B :=
    (hbound i e a planes).trans ((hM (mem_range_self i)).trans (le_max_right _ _))
  refine ⟨hs, ?_⟩
  have hCancel : Real.exp (-δ * |a|) * Real.exp (δ * |a|) = 1 := by
    rw [← Real.exp_add, show -δ * |a| + δ * |a| = 0 by ring, Real.exp_zero]
  calc
    ‖f‖ = ‖Real.exp (-δ * |a|) • (Real.exp (δ * |a|) • f)‖ := by
      rw [smul_smul, hCancel, one_smul]
    _ ≤ ‖Real.exp (-δ * |a|)‖ * ‖Real.exp (δ * |a|) • f‖ :=
      ContinuousLinearMap.opNorm_smul_le _ _
    _ = Real.exp (-δ * |a|) * ‖Real.exp (δ * |a|) • f‖ := by
      rw [Real.norm_eq_abs, abs_of_pos (Real.exp_pos _)]
    _ ≤ Real.exp (-δ * |a|) * B :=
      mul_le_mul_of_nonneg_left hs (Real.exp_nonneg _)
    _ = B * Real.exp (-δ * |a|) := mul_comm _ _

end JainFirst.Unconditional.ContinuationBreakingSlicedInverse
