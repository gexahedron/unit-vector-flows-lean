module

public import JainFirst.Pairwise.NativeTrinePhysicalPhaseSliceInverseQuantitativeSplit

/-!
# Quantitative inversion on one physical phase slice

A continuation breaking has one autonomous translation direction.  The
actual approximate translation column and a seed right inverse determine
an inverse on the kernel of the retained physical phase.  The upper bound
on the full kernel dimension rules out any further null direction; it does
not assume injectivity on the slice or an inverse there.

The finite-dimensional version below reuses the established quantitative
kernel-lift and projection constructions.  Its one-phase specialization
has the kernel-rank bound one, retains the literal derivative and phase,
and supplies both exact range and the original operator-norm estimate.
-/

@[expose] public noncomputable section

open Function Set

namespace JainFirst.Unconditional.ContinuationBreakingSlicedInverse

open JainFirst.Pairwise.TrineAmbient.PhysicalPhaseSlices

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

variable {X Y H : Type}
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  [NormedAddCommGroup H] [NormedSpace ℝ H] [FiniteDimensional ℝ H]

/-- Quantitative inversion on the exact kernel of a finite collection of
physical phases.  The approximate columns supply the kernel directions,
and the dimension upper bound supplies injectivity; neither conclusion is
postulated.  The seed inverse and all operator norms are retained. -/
theorem exists_quantitative_finitePhaseSliceInverse
    (D : X →L[ℝ] Y) (Q : Y →L[ℝ] X) (phase : X →L[ℝ] H) (column : H →L[ℝ] X)
    (hQ : D.comp Q = ContinuousLinearMap.id ℝ Y)
    (hFinite : FiniteDimensional ℝ D.ker)
    (hDim : Module.finrank ℝ D.ker ≤ Module.finrank ℝ H)
    (hSmall : ‖phase.comp column - ContinuousLinearMap.id ℝ H‖ +
      ‖phase‖ * (‖Q‖ * ‖D.comp column‖) ≤ 1 / 2) :
    ∃ R : Y →L[ℝ] X,
      D.comp R = ContinuousLinearMap.id ℝ Y ∧
      R.range = phase.ker ∧
      InjOn D (phase.ker : Set X) ∧
      (D.prod phase).IsInvertible ∧
      Module.finrank ℝ D.ker = Module.finrank ℝ H ∧
      ‖R‖ ≤ (1 + (2 * (‖column‖ + ‖Q‖ * ‖D.comp column‖)) * ‖phase‖) * ‖Q‖ := by
  let : FiniteDimensional ℝ D.ker := hFinite
  obtain ⟨V, hDV, hPhaseV, hV⟩ :=
    exists_quantitative_physicalKernelLift D Q phase column hQ hSmall
  let L : D.ker →ₗ[ℝ] H := (phase.comp D.ker.subtypeL).toLinearMap
  have hL : Surjective L := by
    intro x
    refine ⟨⟨V x, ?_⟩, ?_⟩
    · exact DFunLike.congr_fun hDV x
    · exact DFunLike.congr_fun hPhaseV x
  have hRank : Module.finrank ℝ D.ker = Module.finrank ℝ H :=
    le_antisymm hDim (LinearMap.finrank_le_finrank_of_surjective hL)
  have hInj : Injective L :=
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hRank).mpr hL
  have hZero (x : X) (hDx : D x = 0) (hPhaseX : phase x = 0) : x = 0 := by
    have h : L ⟨x, hDx⟩ = L 0 := by simpa [L] using hPhaseX
    exact congrArg Subtype.val (hInj h)
  have hSlice : InjOn D (phase.ker : Set X) := by
    intro x hx y hy hxy
    apply sub_eq_zero.mp
    apply hZero
    · rw [map_sub, hxy, sub_self]
    · rw [map_sub, show phase x = 0 from hx, show phase y = 0 from hy, sub_self]
  obtain ⟨R, hDR, hPhaseR, hR⟩ :=
    exists_quantitative_rightInverse_into_physicalSlice D Q phase V hQ hDV hPhaseV
  have hRange : R.range = phase.ker := by
    ext x
    constructor
    · rintro ⟨y, rfl⟩
      exact DFunLike.congr_fun hPhaseR y
    · intro hx
      refine ⟨D x, hSlice ?_ hx ?_⟩
      · exact DFunLike.congr_fun hPhaseR (D x)
      · exact DFunLike.congr_fun hDR (D x)
  let A := D.prod phase
  let B : (Y × H) →L[ℝ] X :=
    R.comp (ContinuousLinearMap.fst ℝ Y H) + V.comp (ContinuousLinearMap.snd ℝ Y H)
  have hRight : RightInverse B A := by
    rintro ⟨y, s⟩
    have h₀ : D (R y) = y := DFunLike.congr_fun hDR y
    have h₁ : phase (R y) = 0 := DFunLike.congr_fun hPhaseR y
    have h₂ : D (V s) = 0 := DFunLike.congr_fun hDV s
    have h₃ : phase (V s) = s := DFunLike.congr_fun hPhaseV s
    change (D (R y + V s), phase (R y + V s)) = (y, s)
    simp only [map_add, h₀, h₁, h₂, h₃, add_zero, zero_add]
  have hLeft : LeftInverse B A := by
    intro x
    apply sub_eq_zero.mp
    have h := hRight (A x)
    change (D (B (A x)), phase (B (A x))) = (D x, phase x) at h
    have h₀ : D (B (A x)) = D x := congrArg Prod.fst h
    have h₁ : phase (B (A x)) = phase x := congrArg Prod.snd h
    apply hZero
    · rw [map_sub]
      exact sub_eq_zero.mpr h₀
    · rw [map_sub]
      exact sub_eq_zero.mpr h₁
  have hInv : A.IsInvertible :=
    ⟨ContinuousLinearEquiv.equivOfInverse A B hLeft hRight, rfl⟩
  refine ⟨R, hDR, hRange, hSlice, hInv, hRank, hR.trans ?_⟩
  exact mul_le_mul_of_nonneg_right
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right hV (ContinuousLinearMap.opNorm_nonneg phase)))
    (ContinuousLinearMap.opNorm_nonneg Q)

/-- A single actual approximate translation column gives the exact
continuation phase-slice inverse when the full kernel has rank at most
one.  Its range is the original phase kernel, not a newly selected
complement, and its augmented operator is an isomorphism. -/
theorem exists_quantitative_onePhaseSliceInverse
    (D : X →L[ℝ] Y) (Q : Y →L[ℝ] X) (phase : X →L[ℝ] ℝ) (column : ℝ →L[ℝ] X)
    (hQ : D.comp Q = ContinuousLinearMap.id ℝ Y)
    (hFinite : FiniteDimensional ℝ D.ker)
    (hDim : Module.finrank ℝ D.ker ≤ 1)
    (hSmall : ‖phase.comp column - ContinuousLinearMap.id ℝ ℝ‖ +
      ‖phase‖ * (‖Q‖ * ‖D.comp column‖) ≤ 1 / 2) :
    ∃ R : Y →L[ℝ] X,
      D.comp R = ContinuousLinearMap.id ℝ Y ∧
      R.range = phase.ker ∧
      InjOn D (phase.ker : Set X) ∧
      (D.prod phase).IsInvertible ∧
      Module.finrank ℝ D.ker = 1 ∧
      ‖R‖ ≤ (1 + (2 * (‖column‖ + ‖Q‖ * ‖D.comp column‖)) * ‖phase‖) * ‖Q‖ := by
  have hDim' : Module.finrank ℝ D.ker ≤ Module.finrank ℝ ℝ := by
    simpa only [Module.finrank_self] using hDim
  simpa only [Module.finrank_self] using
    exists_quantitative_finitePhaseSliceInverse D Q phase column hQ hFinite hDim' hSmall

end JainFirst.Unconditional.ContinuationBreakingSlicedInverse

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_quantitative_finitePhaseSliceInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_quantitative_finitePhaseSliceInverse

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_quantitative_onePhaseSliceInverse' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_quantitative_onePhaseSliceInverse
