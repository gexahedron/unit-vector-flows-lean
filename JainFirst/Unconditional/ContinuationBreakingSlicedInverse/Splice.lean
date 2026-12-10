module

public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.TwoPatch
public import JainFirst.Unconditional.ContinuationBreakingSlicedInverse.Uniform

/-!
# Constructing the one-phase inverse from the component operators

The approximate full right inverse is the literal sum of the supplied
component inverses between the target cuts and source patches.  Its defect
is the sum of the forward commutators followed by those same inverses and
cuts.  The reverse source cuts independently give the full-kernel bound.

The final theorem therefore assumes neither a right inverse of the full
operator nor its Fredholmness, kernel rank, or slice injectivity.  It
consumes the exact source and target partitions, the two commutator
budgets, and the original approximate physical translation column.  The
norms and physical phase kernel are unchanged.  Constructing these
geometric cuts and estimates for the retained continuation tubes remains
the native application.
-/

@[expose] public noncomputable section

open Function Set
open scoped BigOperators

namespace JainFirst.Unconditional.ContinuationBreakingSlicedInverse

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3700000

variable {ι X Y : Type} [Fintype ι]
  [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {localSource localTarget : ι → Type}
  [∀ i, NormedAddCommGroup (localSource i)] [∀ i, NormedSpace ℝ (localSource i)]
  [∀ i, NormedAddCommGroup (localTarget i)] [∀ i, NormedSpace ℝ (localTarget i)]

/-- The literal approximate inverse assembled from the given component
inverses, source patches and target cuts. -/
def finiteSplice
    (put : ∀ i, localSource i →L[ℝ] X)
    (localInverse : ∀ i, localTarget i →L[ℝ] localSource i)
    (targetCut : ∀ i, Y →L[ℝ] localTarget i) : Y →L[ℝ] X :=
  ∑ i, (put i).comp ((localInverse i).comp (targetCut i))

/-- The splice bound is derived from the norms of its literal factors. -/
theorem norm_finiteSplice_le
    (put : ∀ i, localSource i →L[ℝ] X)
    (localInverse : ∀ i, localTarget i →L[ℝ] localSource i)
    (targetCut : ∀ i, Y →L[ℝ] localTarget i) :
    ‖finiteSplice put localInverse targetCut‖ ≤
      ∑ i, ‖put i‖ * (‖localInverse i‖ * ‖targetCut i‖) := by
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  exact (ContinuousLinearMap.opNorm_comp_le _ _).trans
    (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _)
      (norm_nonneg (put i)))

/-- The forward defect is exactly the component commutator sum.  The
target partition is used only as its exact operator identity. -/
theorem finiteSplice_defect
    (D : X →L[ℝ] Y) (localD : ∀ i, localSource i →L[ℝ] localTarget i)
    (put : ∀ i, localSource i →L[ℝ] X)
    (targetCut : ∀ i, Y →L[ℝ] localTarget i)
    (targetPut : ∀ i, localTarget i →L[ℝ] Y)
    (localInverse : ∀ i, localTarget i →L[ℝ] localSource i)
    (hInverse : ∀ i,
      (localD i).comp (localInverse i) = ContinuousLinearMap.id ℝ (localTarget i))
    (hPartition : (∑ i, (targetPut i).comp (targetCut i)) = ContinuousLinearMap.id ℝ Y) :
    D.comp (finiteSplice put localInverse targetCut) - ContinuousLinearMap.id ℝ Y =
      ∑ i, (D.comp (put i) - (targetPut i).comp (localD i)).comp
        ((localInverse i).comp (targetCut i)) := by
  ext y
  have hPart : (∑ i, targetPut i (targetCut i y)) = y := by
    simpa only [sum_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply]
      using DFunLike.congr_fun hPartition y
  have hLocal (i : ι) : localD i (localInverse i (targetCut i y)) = targetCut i y :=
    DFunLike.congr_fun (hInverse i) (targetCut i y)
  simp only [finiteSplice, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
    sub_apply, sum_apply, map_sum, hLocal, Finset.sum_sub_distrib, hPart]

/-- Norm control of the full forward defect follows from the individual
forward commutators and the unchanged component inverse and cut norms. -/
theorem norm_finiteSplice_defect_le
    (D : X →L[ℝ] Y) (localD : ∀ i, localSource i →L[ℝ] localTarget i)
    (put : ∀ i, localSource i →L[ℝ] X)
    (targetCut : ∀ i, Y →L[ℝ] localTarget i)
    (targetPut : ∀ i, localTarget i →L[ℝ] Y)
    (localInverse : ∀ i, localTarget i →L[ℝ] localSource i)
    (hInverse : ∀ i,
      (localD i).comp (localInverse i) = ContinuousLinearMap.id ℝ (localTarget i))
    (hPartition : (∑ i, (targetPut i).comp (targetCut i)) = ContinuousLinearMap.id ℝ Y)
    (error : ι → ℝ)
    (hForward : ∀ i, ‖D.comp (put i) - (targetPut i).comp (localD i)‖ ≤ error i) :
    ‖D.comp (finiteSplice put localInverse targetCut) - ContinuousLinearMap.id ℝ Y‖ ≤
      ∑ i, error i * (‖localInverse i‖ * ‖targetCut i‖) := by
  rw [finiteSplice_defect D localD put targetCut targetPut localInverse hInverse hPartition]
  apply (norm_sum_le _ _).trans
  apply Finset.sum_le_sum
  intro i _
  calc
    _ ≤ ‖D.comp (put i) - (targetPut i).comp (localD i)‖ *
        (‖localInverse i‖ * ‖targetCut i‖) :=
      (ContinuousLinearMap.opNorm_comp_le _ _).trans
        (mul_le_mul_of_nonneg_left (ContinuousLinearMap.opNorm_comp_le _ _) (norm_nonneg _))
    _ ≤ _ := mul_le_mul_of_nonneg_right (hForward i)
      (mul_nonneg (norm_nonneg _) (norm_nonneg _))

/-- Construct the full inverse on the exact original one-phase slice
from local right inverses and both actual cut/patch partitions.  All
whole-operator algebraic properties are conclusions.  The physical
normalization is nonzero and leaves the retained slice unchanged. -/
theorem exists_onePhaseInverse_of_component_cuts [CompleteSpace Y]
    (D : X →L[ℝ] Y) (localD : ∀ i, localSource i →L[ℝ] localTarget i)
    (cut : ∀ i, X →L[ℝ] localSource i) (put : ∀ i, localSource i →L[ℝ] X)
    (targetCut : ∀ i, Y →L[ℝ] localTarget i)
    (targetPut : ∀ i, localTarget i →L[ℝ] Y)
    (localInverse : ∀ i, localTarget i →L[ℝ] localSource i)
    (hInverse : ∀ i,
      (localD i).comp (localInverse i) = ContinuousLinearMap.id ℝ (localTarget i))
    (hSourcePartition : (∑ i, (put i).comp (cut i)) = ContinuousLinearMap.id ℝ X)
    (hTargetPartition : (∑ i, (targetPut i).comp (targetCut i)) = ContinuousLinearMap.id ℝ Y)
    (forwardError reverseError : ι → ℝ)
    (hForward : ∀ i,
      ‖D.comp (put i) - (targetPut i).comp (localD i)‖ ≤ forwardError i)
    (hReverse : ∀ i,
      ‖(localD i).comp (cut i) - (targetCut i).comp D‖ ≤ reverseError i)
    (hForwardSmall : (∑ i, forwardError i * (‖localInverse i‖ * ‖targetCut i‖)) ≤ 1 / 2)
    (hReverseSmall : (∑ i, ‖put i‖ * (‖localInverse i‖ * reverseError i)) < 1)
    (hFinite : ∀ i, FiniteDimensional ℝ (localD i).ker)
    (endIndex : ι) (hEnd : Module.finrank ℝ (localD endIndex).ker ≤ 1)
    (hOther : ∀ i, i ≠ endIndex → Module.finrank ℝ (localD i).ker = 0)
    (phase : X →L[ℝ] ℝ) (column : ℝ →L[ℝ] X)
    (c A B C : ℝ) (hc : c ≠ 0) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (hSpliceBound : (∑ i, ‖put i‖ * (‖localInverse i‖ * ‖targetCut i‖)) ≤ A)
    (hPhase : ‖c • phase‖ ≤ B) (hColumn : ‖column‖ ≤ C)
    (hColumnDefect : ‖D.comp column‖ ≤ 1)
    (hPhaseSmall : ‖(c • phase).comp column - ContinuousLinearMap.id ℝ ℝ‖ +
      B * ((2 * A) * ‖D.comp column‖) ≤ 1 / 2) :
    ∃ Q : Y →L[ℝ] X,
      D.comp Q = ContinuousLinearMap.id ℝ Y ∧ Q.range = phase.ker ∧
      InjOn D (phase.ker : Set X) ∧ (D.prod phase).IsInvertible ∧
      Module.finrank ℝ D.ker = 1 ∧
      ‖Q‖ ≤ (1 + 2 * (C + 2 * A) * B) * (2 * A) := by
  obtain ⟨hFiniteD, hRank⟩ := kernel_finite_finrank_le_one_of_single_local_direction
    D localD cut put targetCut localInverse hInverse hSourcePartition reverseError hReverse
    hReverseSmall hFinite endIndex hEnd hOther
  apply exists_onePhaseInverse_of_approximate_splice
    D (finiteSplice put localInverse targetCut) phase column c A B C hc hA hB
    ((norm_finiteSplice_le put localInverse targetCut).trans hSpliceBound)
    ((norm_finiteSplice_defect_le D localD put targetCut targetPut localInverse hInverse
      hTargetPartition forwardError hForward).trans hForwardSmall)
    hFiniteD hRank hPhase hColumn hColumnDefect hPhaseSmall

end JainFirst.Unconditional.ContinuationBreakingSlicedInverse

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.finiteSplice' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.finiteSplice

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.norm_finiteSplice_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.norm_finiteSplice_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.finiteSplice_defect' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.finiteSplice_defect

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.norm_finiteSplice_defect_le' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.norm_finiteSplice_defect_le

/-- info: 'JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_onePhaseInverse_of_component_cuts' depends on axioms: [propext, Classical.choice, Quot.sound] -/
#guard_msgs (whitespace := lax) in
#print axioms JainFirst.Unconditional.ContinuationBreakingSlicedInverse.exists_onePhaseInverse_of_component_cuts
