module

public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Algebra

/-!
# Uniform inversion on the retained one-phase slice

The approximate splice is corrected before removing the physical phase.
All norms are those of the displayed source and target.  The source may
depend on the breaking and neck length; no identification of these spaces
is assumed.  Rescaling a physical phase changes neither its kernel nor the
inverse on that kernel.  Uniform bounds are asserted only for that inverse,
not for the inverse of the unscaled augmented operator.

The actual continuation cutoffs and physical columns must still supply the
estimates in these theorems.  In particular, component regularity alone is
not a premise from which a uniform splice estimate is inferred.
-/

@[expose] public noncomputable section

open Filter Function Set
open scoped Topology

namespace JainFirst.Unconditional.ContinuationBreakingSlicedInverse

set_option autoImplicit false
set_option maxHeartbeats 1500000

section Rescale

variable {X Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- A nonzero normalization leaves the literal physical phase kernel fixed. -/
theorem ker_smul_phase (phase : X →L[ℝ] ℝ) (c : ℝ) (hc : c ≠ 0) :
    (c • phase).ker = phase.ker := by
  ext x
  change c * phase x = 0 ↔ phase x = 0
  simp only [mul_eq_zero, hc, false_or]

/-- Augmented invertibility transfers back from a nonzero phase normalization.
No norm bound on this augmented inverse is asserted. -/
theorem isInvertible_prod_of_scaled_phase
    (D : X →L[ℝ] Y) (phase : X →L[ℝ] ℝ) (c : ℝ) (hc : c ≠ 0)
    (h : (D.prod (c • phase)).IsInvertible) : (D.prod phase).IsInvertible := by
  obtain ⟨e, he⟩ := h
  let forward : (Y × ℝ) →L[ℝ] (Y × ℝ) :=
    (ContinuousLinearMap.fst ℝ Y ℝ).prod (c⁻¹ • ContinuousLinearMap.snd ℝ Y ℝ)
  let backward : (Y × ℝ) →L[ℝ] (Y × ℝ) :=
    (ContinuousLinearMap.fst ℝ Y ℝ).prod (c • ContinuousLinearMap.snd ℝ Y ℝ)
  have hLeft : LeftInverse backward forward := by
    rintro ⟨y, s⟩
    change (y, c * (c⁻¹ * s)) = (y, s)
    simp only [← mul_assoc, mul_inv_cancel₀ hc, one_mul]
  have hRight : RightInverse backward forward := by
    rintro ⟨y, s⟩
    change (y, c⁻¹ * (c * s)) = (y, s)
    simp only [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  let rescale := ContinuousLinearEquiv.equivOfInverse forward backward hLeft hRight
  refine ⟨e.trans rescale, ?_⟩
  apply ContinuousLinearMap.ext
  intro x
  have hx : e x = (D x, c * phase x) := DFunLike.congr_fun he x
  change forward (e x) = (D x, phase x)
  rw [hx]
  change (D x, c⁻¹ * (c * phase x)) = (D x, phase x)
  simp only [← mul_assoc, inv_mul_cancel₀ hc, one_mul]

/-- Correct a bounded approximate splice, remove its one physical phase,
and return to the original unscaled phase.  The displayed constant bounds
the inverse in the original full-source norm. -/
theorem exists_onePhaseInverse_of_approximate_splice [CompleteSpace Y]
    (D : X →L[ℝ] Y) (splice : Y →L[ℝ] X)
    (phase : X →L[ℝ] ℝ) (column : ℝ →L[ℝ] X)
    (c A B C : ℝ) (hc : c ≠ 0) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hSplice : ‖splice‖ ≤ A)
    (hDefect : ‖D.comp splice - ContinuousLinearMap.id ℝ Y‖ ≤ 1 / 2)
    (hFinite : FiniteDimensional ℝ D.ker) (hDim : Module.finrank ℝ D.ker ≤ 1)
    (hPhase : ‖c • phase‖ ≤ B) (hColumn : ‖column‖ ≤ C)
    (hColumnDefect : ‖D.comp column‖ ≤ 1)
    (hSmall : ‖(c • phase).comp column - ContinuousLinearMap.id ℝ ℝ‖ +
      B * ((2 * A) * ‖D.comp column‖) ≤ 1 / 2) :
    ∃ Q : Y →L[ℝ] X,
      D.comp Q = ContinuousLinearMap.id ℝ Y ∧ Q.range = phase.ker ∧
      InjOn D (phase.ker : Set X) ∧ (D.prod phase).IsInvertible ∧
      Module.finrank ℝ D.ker = 1 ∧
      ‖Q‖ ≤ (1 + 2 * (C + 2 * A) * B) * (2 * A) := by
  obtain ⟨Q₀, hQ₀, hQ₀Bound⟩ :=
    JainFirst.StripGluing.exists_rightInverse_of_approx_half D splice hDefect
  have hQBound : ‖Q₀‖ ≤ 2 * A :=
    hQ₀Bound.trans (mul_le_mul_of_nonneg_left hSplice (by norm_num))
  have hTwoA : 0 ≤ 2 * A := by positivity
  have hSmall' : ‖(c • phase).comp column - ContinuousLinearMap.id ℝ ℝ‖ +
      ‖c • phase‖ * (‖Q₀‖ * ‖D.comp column‖) ≤ 1 / 2 := by
    apply le_trans _ hSmall
    exact add_le_add le_rfl (mul_le_mul hPhase
      (mul_le_mul_of_nonneg_right hQBound (norm_nonneg _))
      (mul_nonneg (norm_nonneg _) (norm_nonneg _)) hB)
  obtain ⟨Q, hDQ, hRange, hInj, hAug, hRank, hNorm⟩ :=
    exists_quantitative_onePhaseSliceInverse D Q₀ (c • phase) column hQ₀ hFinite hDim hSmall'
  have hKer := ker_smul_phase phase c hc
  refine ⟨Q, hDQ, hRange.trans hKer, hKer ▸ hInj,
    isInvertible_prod_of_scaled_phase D phase c hc hAug, hRank, hNorm.trans ?_⟩
  have hProduct : ‖Q₀‖ * ‖D.comp column‖ ≤ 2 * A := by
    have h := mul_le_mul hQBound hColumnDefect (norm_nonneg _) hTwoA
    simpa only [mul_one] using h
  have hLift : 2 * (‖column‖ + ‖Q₀‖ * ‖D.comp column‖) * ‖c • phase‖ ≤
      2 * (C + 2 * A) * B :=
    mul_le_mul (mul_le_mul_of_nonneg_left (add_le_add hColumn hProduct) (by norm_num))
      hPhase (norm_nonneg _) (by linarith [norm_nonneg column])
  exact mul_le_mul (add_le_add le_rfl hLift) hQBound (norm_nonneg _)
    (by linarith [mul_nonneg (show 0 ≤ 2 * (C + 2 * A) by linarith [norm_nonneg column]) hB])

end Rescale

section Family

variable {ι : Type} {X : ι → ℝ → Type} {Y : ι → ℝ → Type}
  [∀ i R, NormedAddCommGroup (X i R)] [∀ i R, NormedSpace ℝ (X i R)]
  [∀ i R, NormedAddCommGroup (Y i R)] [∀ i R, NormedSpace ℝ (Y i R)]
  [∀ i R, CompleteSpace (Y i R)]

/-- Uniform errors tending to zero give one later neck and one inverse
bound for the same phase kernels, even when the completed source spaces
depend on the member and neck.  A nonzero phase rescaling is permitted;
the returned inverse has the original phase kernel as its exact range. -/
theorem exists_uniform_onePhaseInverse
    (D : ∀ i R, X i R →L[ℝ] Y i R) (splice : ∀ i R, Y i R →L[ℝ] X i R)
    (phase : ∀ i R, X i R →L[ℝ] ℝ) (column : ∀ i R, ℝ →L[ℝ] X i R)
    (scale : ι → ℝ → ℝ) (start A B C : ℝ)
    (hA : 0 ≤ A) (hB : 0 ≤ B) (hC : 0 ≤ C)
    (error phaseError columnError : ℝ → ℝ)
    (hError : Tendsto error atTop (𝓝 0))
    (hPhaseError : Tendsto phaseError atTop (𝓝 0))
    (hColumnError : Tendsto columnError atTop (𝓝 0))
    (hEstimates : ∀ i R, start ≤ R →
      scale i R ≠ 0 ∧ ‖splice i R‖ ≤ A ∧
      ‖(D i R).comp (splice i R) - ContinuousLinearMap.id ℝ (Y i R)‖ ≤ error R ∧
      FiniteDimensional ℝ (D i R).ker ∧ Module.finrank ℝ (D i R).ker ≤ 1 ∧
      ‖scale i R • phase i R‖ ≤ B ∧ ‖column i R‖ ≤ C ∧
      ‖(scale i R • phase i R).comp (column i R) - ContinuousLinearMap.id ℝ ℝ‖ ≤ phaseError R ∧
      ‖(D i R).comp (column i R)‖ ≤ columnError R) :
    ∃ M : ℝ, 0 < M ∧ ∃ N : ℝ, start ≤ N ∧ ∀ i R, N ≤ R →
      ∃ Q : Y i R →L[ℝ] X i R,
        (D i R).comp Q = ContinuousLinearMap.id ℝ (Y i R) ∧ Q.range = (phase i R).ker ∧
        InjOn (D i R) ((phase i R).ker : Set (X i R)) ∧
        ((D i R).prod (phase i R)).IsInvertible ∧
        Module.finrank ℝ (D i R).ker = 1 ∧ ‖Q‖ ≤ M := by
  have hSmallLimit : Tendsto (fun R ↦ phaseError R + B * ((2 * A) * columnError R))
      atTop (𝓝 0) := by
    simpa only [mul_zero, add_zero] using
      hPhaseError.add ((hColumnError.const_mul (2 * A)).const_mul B)
  have hOne : ∀ᶠ R in atTop, columnError R < 1 :=
    (tendsto_order.1 hColumnError).2 1 zero_lt_one
  have hHalf : ∀ᶠ R in atTop, error R < 1 / 2 :=
    (tendsto_order.1 hError).2 (1 / 2) (by norm_num)
  have hSmall : ∀ᶠ R in atTop, phaseError R + B * ((2 * A) * columnError R) < 1 / 2 :=
    (tendsto_order.1 hSmallLimit).2 (1 / 2) (by norm_num)
  obtain ⟨N, hN⟩ := eventually_atTop.1 (hHalf.and (hOne.and hSmall))
  let bound := (1 + 2 * (C + 2 * A) * B) * (2 * A)
  have hBound : 0 ≤ bound := by dsimp [bound]; positivity
  refine ⟨1 + bound, by linarith, max start N, le_max_left _ _, ?_⟩
  intro i R hR
  have hStart : start ≤ R := (le_max_left _ _).trans hR
  have hTail : N ≤ R := (le_max_right _ _).trans hR
  obtain ⟨hc, hS, hE, hFinite, hDim, hP, hU, hPU, hDU⟩ := hEstimates i R hStart
  obtain ⟨hEHalf, hDUOne, hPUSmall⟩ := hN R hTail
  have hNativeSmall :
      ‖(scale i R • phase i R).comp (column i R) - ContinuousLinearMap.id ℝ ℝ‖ +
        B * ((2 * A) * ‖(D i R).comp (column i R)‖) ≤ 1 / 2 := by
    apply le_trans _ hPUSmall.le
    exact add_le_add hPU (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_left hDU (by positivity)) hB)
  obtain ⟨Q, hQ, hRange, hInj, hAug, hRank, hNorm⟩ :=
    exists_onePhaseInverse_of_approximate_splice (D i R) (splice i R)
      (phase i R) (column i R) (scale i R) A B C hc hA hB hS
      (hE.trans hEHalf.le) hFinite hDim hP hU (hDU.trans hDUOne.le) hNativeSmall
  exact ⟨Q, hQ, hRange, hInj, hAug, hRank, hNorm.trans (by dsimp [bound]; linarith)⟩

end Family

end JainFirst.Unconditional.ContinuationBreakingSlicedInverse
